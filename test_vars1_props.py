#!/usr/bin/env python3
"""Property-based invariant suite for VARS-1 (`vars1.py` at f69313a).

Random admission sequences are generated from a seeded `random.Random` (Hypothesis is not installed in this
workspace's Python). A sequence is a *program*: a list of commits, each a list of symbolic ops (genesis, scope
rotation, foreign scope, local/foreign cell with random relies/supersedes/retires/invalidates/attests edges,
same-name rebinding, ACCEPTANCE chains, checkpoints/verdicts, late detached seals). An interpreter turns a program
into real cells and seals, runs every commit through `GitVarsRepo.admit_and_advance`, and on every admitted tip
checks:

  I1  at most one Active local cell per H_slot_name
  I2  Stale equals a from-scratch least fixed point (oracle written from spec §4.2 Pass 2, order-free)
  I3  no Active cell has a supersedes edge that the spec §4.1 fold does not authorize (oracle from the spec);
      I3b additionally compares the whole latched edge set with that oracle;
      I3c compares the acceptance, custom-schema and scope Authorized latches with a spec oracle (latches 1, 2, 4)
  I4  every Settled contract/decision with required_comp has a REPLAYED witness: a checkpoint that a full replay from
      ComputationRoot reproduces (state bytes, NORMAL_FORM) with term_hash == expected_outcome, or, for
      expected_outcome = H_CYCLE_PROVEN, a cycle witness of that computation that verify_cycle proves
  I5  latches (scope, acceptance, schema, edge) never unlatch across commits
  I6  the lens is independent of dict iteration order (shuffled CAS dicts in-process) and of PYTHONHASHSEED
  I7  the scope cell the fold governs with is the unique Active local schema.scope cell; I7b it is the scope the
      interpreter governs with (under v2, after the rotation delay it keeps from the spec)
  I0  admit/lens never raise anything but VarsError (a TwinDivergence between the rules kernel and its Python twin
      is such a crash), and an admitted tip's lens never raises
  I8  a fresh run of the rules kernel on the lens's kernel input reproduces its Passes 1-2
  I11 Pass 3 recomputed from the kernel's input and output alone (`pass3_at_tip`, what a client holding a projection
      bundle computes) equals the lens's Settled for every contract and decision without required_comp
  I13 a key's INVALID verdict withdraws its own endorsement and no other key's: Settled equals §4.2 over the input's
      indices, and the sequences reach tips where the earlier reading (any policy key blocks the verifier id) differs;
      Grounded is the least fixed point of its equation, by simultaneous rounds from below, implies Settled, and a
      client's two bounds (`grounded_at_tip`) hold it; the sequences reach a Settled contract that is not Grounded
  I14 every two tips of a sequence read as one history from their kernel inputs alone (`compare_histories`): an honest
      witness of one chain is never named as a forker
  I12 on generated finite transition tables and cycle witnesses, true and false, `sigma_resume.verify_cycle` (with the
      table as its transition) and the gate's cycle check (`vars1.gate_cycle_witness`) give the verdict of the model's
      own checker, `checkCycle` of proofs/Vars1/Cycle.lean compiled as `vars1cycle`, and Pass 3's
      (`vars1.cycle_witness_answers`) counts a witness exactly when the model proves it, for a contract of its own
      computation expecting `H_CYCLE_PROVEN`
  I15 `ExecFrame.lean` (`vars1exec` FR/DL) matches `experiments/witness/frame.py:frame` on all 9 fields,
      `experiments/witness/delta.py:dirty`, and `frame.py:touches` across v1 and v2 generated tips and deltas.
  I16 `ExecCut.lean` (`vars1exec` CT) matches `GitVarsRepo.power["grounded"]` on eligible decisions/contracts.
  I17 `ExecPivot.lean` (`vars1exec` PV) matches `tools/minds_chain.py:NextTip.predict` (`refused` and `flips` on
      `Settled` and `Grounded`) across all non-seal menu acts on v1 and v2 generated tips.
  I18 `ExecLag.lean` (`vars1exec` LG) matches `vars1.py:lag` across seeded random two-scope `(alpha, beta)` histories
      (both v1 and v2): `drop-acceptance`, `invalidate-source-here`, `accept`, `cross-seal`, `out-of-reach`,
      multi-hop `pinned_by`, multi-hop `rests_here`, and historical `at` queries.
  I19 a history written twice, once with cells, seals and scopes of keys no local scope names in the same commits
      (`Stranger`): every status, the governing scope and every `power` table of its own cells read the same, and no
      commit the gate took without them is refused with others in their place

A second run writes sequences whose genesis names H_LENS_KERNEL_V2 and checks I0-I11 (I9 reads the v2 input's typed
references and checks Passes 1–3 and Grounded via `vars1exec` against both `verify/minds_verify.py` and `vars1.py`; I10 runs the model's v2 fold, `proofs/Vars1/Fold2.lean`). The interpreter keeps the rotation delay of §4.1 latch 4a from the spec's words, so the oracles
see the governing scope; the Stale oracle reads typed references; and the generator adds v2-only variants (a peer
contract naming a foreign verdict in a `hash` slot, consent seals, early rotations) that a v1 seed never draws.

A third run walks from a few of those histories through changed kernel inputs, and compares both kernels with the model
(I9, I10) where the generator seldom or never goes; it is also what tells a mutant of either kernel from the rules.

Failing programs are shrunk greedily (drop commits, ops, signers, edges) and frozen below as named regression
tests. Run `VARS1_PBT_SEQS=400 python3 test_vars1_props.py` for a longer exploration; the default stays < 2 min.
"""
from __future__ import annotations

import copy
import dataclasses
import importlib.util
import json
import os
import random
import struct
import re
import subprocess
import sys
import tempfile
import unittest
from itertools import islice
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

ROOT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT_DIR))

import sigma_glyph as SG  # noqa: E402
import sigma_resume as SR  # noqa: E402
import vars1 as V  # noqa: E402


def _load_witness_mod(name: str, rel_path: str):
    spec = importlib.util.spec_from_file_location(name, ROOT_DIR / rel_path)
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    return mod


FR = _load_witness_mod("_props_witness_frame", "experiments/witness/frame.py")
_prev_frame = sys.modules.get("frame")
sys.modules["frame"] = FR
try:
    DX = _load_witness_mod("_props_witness_delta", "experiments/witness/delta.py")
finally:
    if _prev_frame is None:
        sys.modules.pop("frame", None)
    else:
        sys.modules["frame"] = _prev_frame

SCOPE = "core"
PEERS = ("peerB", "peerC")
# K0..k2: local roster candidates, k3/k4: peer keys, k5: outsider (may enter via rotation). Rosters may overlap.
SKS = [bytes([i + 1]) * 32 for i in range(6)]
STRANGERS = [6, 7]  # I19's keys: no generated scope, local or a peer's, ever names them, and no other generator draws them
SKS += [bytes([i]) * 32 for i in (201, 202)]
PKS = [V.ed25519_pubkey(sk) for sk in SKS]
LOCAL_KEYS = [0, 1, 2]

# ---------------------------------------------------------------------------
# Book I fixtures: an honest computation APPLY(I, K) ->* K, and a computation of I whose "fake" states carry K
# ---------------------------------------------------------------------------
_APP_IK = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
_H_APP = V.sha256(_APP_IK)
_ENV_H = SR.Environment([_H_APP], {_H_APP: _APP_IK})
_ENV_I = SR.Environment([], {})
COMP_ATOMS: Dict[bytes, bytes] = {}


def _put(atoms: Dict[bytes, bytes], raw: bytes) -> bytes:
    h = V.sha256(raw)
    atoms[h] = raw
    return h


_put(COMP_ATOMS, _APP_IK)
COMP = {
    "honest": _put(COMP_ATOMS, V.atom_computation_root(_H_APP, _put(COMP_ATOMS, V.atom_environment([_H_APP])))),
    "fake": _put(COMP_ATOMS, V.atom_computation_root(V.H_I, _put(COMP_ATOMS, V.atom_environment([])))),
}
_d, _i, _s = SR.start(COMP["honest"].hex(), _H_APP)
_PAUSED = SR.advance(_d, _i, _s, _ENV_H, additional_credit=0)
_NF = SR.advance(_PAUSED.checkpoint, _PAUSED.checkpoint_id, _PAUSED.state_bytes, _ENV_H, additional_credit=10)
_d, _i, _s = SR.start(COMP["fake"].hex(), V.H_I)
_I_NF = SR.advance(_d, _i, _s, _ENV_I, additional_credit=0)
_FAKE_K = b"SGS1" + COMP["fake"] + _NF.state_bytes[36:]
BIG = 10_000_001  # one ATP above the verifier ceiling -> NOT_ASSESSED at the gate

# Variant -> (comp, state_bytes, credit_total, spent_total, peak, outcome_text, actions of the transition)
_NF_ACTIONS = _NF.checkpoint["transition_claim"]["actions"]
CKPT_VARIANTS = {
    "h_paused0": ("honest", _PAUSED.state_bytes, 0, 0, _PAUSED.checkpoint["peak_semantic_size"], "PAUSED", 0),
    "h_nf": ("honest", _NF.state_bytes, 10, _NF.checkpoint["spent_total"], _NF.checkpoint["peak_semantic_size"], "NORMAL_FORM", _NF_ACTIONS),
    "h_nf_claims_paused": ("honest", _NF.state_bytes, 10, _NF.checkpoint["spent_total"], _NF.checkpoint["peak_semantic_size"], "PAUSED", _NF_ACTIONS),
    "h_nf_wrong_actions": ("honest", _NF.state_bytes, 10, _NF.checkpoint["spent_total"], _NF.checkpoint["peak_semantic_size"], "NORMAL_FORM", _NF_ACTIONS + 1),
    "i_nf": ("fake", _I_NF.state_bytes, 0, 0, _I_NF.checkpoint["peak_semantic_size"], "NORMAL_FORM", 0),
    "f_big_paused": ("fake", _FAKE_K, BIG, BIG, _NF.checkpoint["peak_semantic_size"], "PAUSED", 0),
    "f_big_nf": ("fake", _FAKE_K, BIG, BIG, _NF.checkpoint["peak_semantic_size"], "NORMAL_FORM", 0),
    "f_small_nf": ("fake", _FAKE_K, 10, 4, _NF.checkpoint["peak_semantic_size"], "NORMAL_FORM", 0),
}
# A computation that never stops: `M M` under the rich profile (`ski+Y+M+W`); the input thunk is forced for 3 ATP, then
# `M M -> M M` costs 2 and returns to the same state. Cycle witness variant -> (entry_spent, cycle_actions, cycle_cost):
# a true one, one whose period is above the 10^7 ceiling (NOT_ASSESSED at the gate), one the gate refuses.
_APP_MM = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=SR.M_H, right=SR.M_H)
_H_MM = _put(COMP_ATOMS, _APP_MM)
COMP["cycle"] = _put(COMP_ATOMS, V.atom_computation_root(_H_MM, _put(COMP_ATOMS, V.atom_environment([_H_MM])),
                                                         SR.RICH_RUNTIME_ID, SR.RICH_COST_MODEL_ID))
_d, _i, _s = SR.start(COMP["cycle"].hex(), _H_MM)
_MM_ENTRY = SR.advance(_d, _i, _s, SR.Environment([_H_MM], {_H_MM: _APP_MM}), 3, runtime=SR.RICH_RUNTIME_ID).state_bytes
CYCLE_VARIANTS = {"true": (3, 1, 2), "big": (3, 1, BIG), "bad_cost": (3, 1, 3)}
EXP = {"K": V.H_K, "I": V.H_I, "EMPTY": V.H_EMPTY, "CYCLE": V.H_CYCLE_PROVEN}
# What the v2 exploration reached, so its test can tell it reached it: evaluated contracts and decisions where reading
# the v2 input's payloads and slots by value (as v1 does) would change Pass 3 (I11's power over the reading), and
# rotations whose wait (§4.1 latch 4a) ended by the removed keys' seals or by its 16 commits
POWER: Dict[str, int] = {"v2_reading_decides": 0, "wait_ended_by_consent": 0, "wait_expired": 0,
                         "withdrawal_decides": 0, "settled_not_grounded": 0}
STATUS_KEYS = ("accepted", "invalidated", "effective", "retired", "superseded", "active", "stale", "settled", "provisional")


# ---------------------------------------------------------------------------
# Harness repos: memoize read_cas_tree per (immutable) commit; optionally shuffle dict order (I6)
# ---------------------------------------------------------------------------
class MemoRepo(V.GitVarsRepo):
    def __init__(self, repo_dir, shuffle_rng: Optional[random.Random] = None, shared=None):
        super().__init__(repo_dir)
        self._tree_memo = shared if shared is not None else {}
        self._shuffle = shuffle_rng

    def build_candidate_commit(self, scope, atoms, cells, seals, parent_commit=None, extra_tree_entries=None):
        # Speed only: write all new blobs with one `git hash-object` so the parent's per-blob calls hit its cache.
        raws = [r for r in [*atoms.values(), *(c.encode() for c in cells), *(s.encode() for s in seals)]
                if r not in self._oid_by_raw]
        raws = list(dict.fromkeys(raws))
        if raws:
            with tempfile.TemporaryDirectory() as td:
                paths = []
                for n, r in enumerate(raws):
                    p = Path(td) / str(n)
                    p.write_bytes(r)
                    paths.append(str(p))
                oids = self._git("hash-object", "-w", "--stdin-paths",
                                 input_bytes=("\n".join(paths) + "\n").encode()).decode().split()
            for r, oid in zip(raws, oids):
                self._oid_by_raw[r] = oid
                self._blob_by_oid[oid] = r
        return super().build_candidate_commit(scope, atoms, cells, seals, parent_commit, extra_tree_entries)

    def _shuffled(self, dicts):
        out = []
        for d in dicts:
            items = list(d.items())
            if self._shuffle is not None:
                self._shuffle.shuffle(items)
            out.append(dict(items))
        return tuple(out)

    def read_cas_tree(self, commit_oid):
        hit = self._tree_memo.get(commit_oid)
        if hit is None:
            hit = super().read_cas_tree(commit_oid)
            self._tree_memo[commit_oid] = hit
        return self._shuffled(hit)

    def read_commit_delta(self, commit_oid):
        # the fold and the kernel facts read the chain as per-commit deltas: shuffle those too (I6)
        return self._shuffled(super().read_commit_delta(commit_oid))


def lens_digest(lens: dict) -> Dict[str, List[str]]:
    return {k: sorted(cid.hex() for cid, v in lens[k].items() if v) for k in STATUS_KEYS}


def fold_latches(fold: dict) -> Dict[str, Set]:
    return {
        "scope": set(fold["latched_scope_auth"]),
        "acc": set(fold["latched_acc_auth"]),
        "schema": set(fold["latched_schema_auth"]),
        "edge": set(fold["latched_edge_auth"]),
    }


# ---------------------------------------------------------------------------
# Interpreter: program (list of commits of ops) -> real cells/seals -> admit_and_advance
# ---------------------------------------------------------------------------
class Interp:
    def __init__(self, path: Path, rules: bytes = V.H_LENS_KERNEL):
        self.path = path
        self.rules = rules  # every local and foreign scope cell names these rules (genesis stores the module)
        # §4.1 latch 4a, kept here from the spec's words (not asked of the host): under v2 a rotation whose removed
        # keys have not all sealed it waits; the old scope governs until the commit that completes their seals, or
        # the 16th commit after its admission. {"h", "base": handles, "t": its commit's index, "removed": key indices}
        self.waiting: Optional[dict] = None
        subprocess.run(["git", "-C", str(path), "init", "-q"], check=True)
        self.repo = MemoRepo(path)
        self.tip: Optional[str] = None
        self.ids: Dict[str, bytes] = {}  # handle -> cell id
        self.meta: Dict[str, dict] = {}  # handle -> {origin, kind, name, ...}
        self.cell_by_id: Dict[bytes, V.Cell] = {c.id: c for c in V.STD_SCHEMAS.values()}
        self.seals: Dict[bytes, V.Seal] = {}
        self.atoms: Dict[bytes, bytes] = dict(V.STD_SCHEMA_ATOMS)
        self.cur: Optional[str] = None  # handle of the active local scope
        self.history: List[dict] = []  # per admitted commit: scope id at start, cells, seals, new ids
        self.tips: List[str] = []
        self.crashes: List[str] = []

    # -- helpers ------------------------------------------------------------------------------------------
    def _snapshot(self):
        return (self.tip, dict(self.ids), copy.deepcopy(self.meta), dict(self.cell_by_id), dict(self.seals),
                dict(self.atoms), self.cur, copy.deepcopy(self.waiting))

    def _restore(self, snap):
        self.tip, self.ids, self.meta, self.cell_by_id, self.seals, self.atoms, self.cur, self.waiting = snap

    def _consented(self, w: dict) -> bool:
        """Every removed key of the waiting rotation `w` has sealed its scope under the scope it supersedes."""
        sid, base = self.ids[w["h"]], self.ids[w["base"]]
        sealed = {x.actor_pubkey for x in self.seals.values() if x.h_target == sid and x.h_scope_ctx == base}
        return all(PKS[k] in sealed for k in w["removed"])

    def _hv(self, atoms, ids: List[bytes]) -> bytes:
        return _put(atoms, V.atom_hvec(ids))

    def _pol(self, atoms, thr: int, keys: List[int]) -> bytes:
        return _put(atoms, V.atom_pol1(thr, self._hv(atoms, [PKS[k] for k in keys])))

    def _ref(self, hs: List[str]) -> List[bytes]:
        return sorted({self.ids[h] for h in hs if h in self.ids})

    def roster(self, h: Optional[str] = None) -> Tuple[List[int], List[int]]:
        m = self.meta[h or self.cur]
        return m["adm"], m["acc"]

    # -- one commit -----------------------------------------------------------------------------------------
    def exec_commit(self, ops: List[dict]) -> bool:
        snap = self._snapshot()
        atoms: Dict[bytes, bytes] = {}
        new_cells: List[V.Cell] = []
        new_seals: List[V.Seal] = []
        scope_at_start = self.ids.get(self.cur) if self.cur else None
        next_cur = self.cur
        try:
            for op in ops:
                kind = op["op"]
                if kind in ("genesis", "rotate", "fscope"):
                    origin = SCOPE if kind != "fscope" else op["peer"]
                    adm = op["adm"] if kind != "fscope" else op["keys"]
                    acc = op["acc"] if kind != "fscope" else op["keys"]
                    adm_thr = op["adm_thr"] if kind != "fscope" else op["thr"]
                    acc_thr = op["acc_thr"] if kind != "fscope" else op["thr"]
                    kw = {}
                    sup = self._ref(op.get("edges", {}).get("supersedes", [])) if kind == "fscope" else []
                    if sup:
                        kw = dict(h_supersedes=self._hv(atoms, sup), h_loss=_put(atoms, V.atom_utf8(f"fscope {op['h']}")))
                    if kind == "rotate":
                        if self.cur not in self.ids:
                            continue
                        kw = dict(h_supersedes=self._hv(atoms, [self.ids[self.cur]]),
                                  h_loss=_put(atoms, V.atom_utf8(f"rotate {op['h']}")))
                    payload = origin if kind == "genesis" else f"{origin}#{op['h']}"
                    cell = V.Cell(
                        h_schema=V.H_SCHEMA["scope"],
                        h_slot_name=_put(atoms, V.atom_utf8(f"{origin}/SCOPE")),
                        h_payload=_put(atoms, V.atom_utf8(payload)),
                        slots=(self._pol(atoms, adm_thr, adm), self._pol(atoms, acc_thr, acc), self.rules),
                        **kw,
                    )
                    ctx = cell.id if kind != "rotate" else self.ids[self.cur]
                    for k in op["signers"]:
                        new_seals.append(V.Seal.sign(SKS[k], cell.id, ctx))
                    self._register(op["h"], cell, new_cells, origin=origin, kind="scope", name=f"{origin}/SCOPE",
                                   adm=list(adm), acc=list(acc), adm_thr=adm_thr)
                    if kind == "genesis":
                        atoms.update(COMP_ATOMS)
                        if self.rules != V.H_LENS_KERNEL:
                            atoms[self.rules] = V.RULES_ATOMS[self.rules]
                    if kind in ("genesis", "rotate"):
                        next_cur = op["h"]
                elif kind == "cell":
                    cell = self._build_cell(op, atoms)
                    if cell is None:
                        continue
                    if op["origin"] == SCOPE:
                        ctx = self.ids.get(self.cur)
                    else:
                        ctx = self.ids.get(op.get("ctx"))
                    if ctx is None:
                        continue
                    for k in op["signers"]:
                        new_seals.append(V.Seal.sign(SKS[k], cell.id, ctx))
                    self._register(op["h"], cell, new_cells, origin=op["origin"], kind=op["kind"], name=op["name"],
                                   **{k: op[k] for k in ("tier", "req", "exp", "pol", "schema") if k in op})
                elif kind == "seal":
                    if op["target"] not in self.ids:
                        continue
                    ctx = self.ids.get(op["ctx"]) if op.get("ctx") else self.ids.get(self.cur)
                    if ctx is None:
                        continue
                    new_seals.append(V.Seal.sign(SKS[op["key"]], self.ids[op["target"]], ctx))
                else:
                    raise ValueError(f"unknown op {kind}")
            if not new_cells and not new_seals:
                self._restore(snap)
                return False
            cells_arg = list(V.STD_SCHEMAS.values()) + new_cells if self.tip is None else new_cells
            atoms_arg = {**V.STD_SCHEMA_ATOMS, **atoms} if self.tip is None else atoms
            cand = self.repo.build_candidate_commit(SCOPE, atoms_arg, cells_arg, new_seals, parent_commit=self.tip)
            self.repo.admit_and_advance(SCOPE, cand, expected_old=self.tip)
        except V.VarsError as e:
            self._restore(snap)
            self.last_reject = str(e)
            return False
        except Exception as e:  # noqa: BLE001  (the gate refused, but not with VarsError: record, treat as rejected)
            self._restore(snap)
            self.crashes.append(f"non-VarsError during admission: {type(e).__name__}: {str(e)[:120]}")
            return False
        for c in new_cells:
            self.cell_by_id[c.id] = c
        for s in new_seals:
            self.seals[s.id] = s
        self.atoms.update(atoms)
        i = len(self.history)  # this commit's index
        if V.KNOWN_RULES[self.rules] == "v2" and self.cur is not None and next_cur != self.cur:
            m0, m1 = self.meta[self.cur], self.meta[next_cur]
            removed = {k for pol in ("adm", "acc") for k in set(m0[pol]) - set(m1[pol])}
            self.waiting = {"h": next_cur, "base": self.cur, "t": i, "removed": sorted(removed)}
            next_cur = self.cur
        waiting_id, governs = None, None
        if self.waiting is not None:
            if self._consented(self.waiting) or i >= self.waiting["t"] + 16:
                governs = self.ids[self.waiting["h"]]  # it governs from the next commit; its edge latches now
                next_cur = self.waiting["h"]
                POWER["wait_ended_by_consent" if i < self.waiting["t"] + 16 else "wait_expired"] += i > self.waiting["t"]
                self.waiting = None
            else:
                waiting_id = self.ids[self.waiting["h"]]
        self.cur = next_cur
        self.tip = cand
        self.tips.append(cand)
        self.history.append({
            "scope": scope_at_start if scope_at_start is not None else self.ids[next_cur],
            "cells": dict(self.cell_by_id),
            "seals": list(self.seals.values()),
            "new": {c.id for c in new_cells},
            "waiting": waiting_id,  # a local scope whose supersedes edge latch 3 withholds at this commit (4a)
            "governs": governs,  # a scope that stopped waiting at this commit: its supersedes edge latches here
        })
        return True

    def _register(self, h, cell, new_cells, **meta):
        self.ids[h] = cell.id
        self.meta[h] = meta
        self.cell_by_id[cell.id] = cell
        new_cells.append(cell)

    def _build_cell(self, op: dict, atoms) -> Optional[V.Cell]:
        cell = self._build_cell_typed(op, atoms)
        bad = op.get("bad")
        if cell is None or not bad:
            return cell
        # Wrong-typed slot value (the gate checks existence, not the schema's declared slot type)
        val = {"K": V.H_K, "EMPTY": V.H_EMPTY}.get(bad["val"])
        if bad["val"] == "utf8":
            val = _put(atoms, V.atom_utf8("not a typed value"))
        elif bad["val"] == "env":
            val = _put(atoms, V.atom_environment([]))
        elif bad["val"].startswith("cell:"):
            val = self.ids.get(bad["val"][5:])
        if val is None or bad["slot"] >= len(cell.slots):
            return cell
        slots = list(cell.slots)
        slots[bad["slot"]] = val
        kw = {}
        if op["kind"] == "checkpoint" and bad["slot"] == 0:
            kw["h_payload"] = _put(atoms, b"SGS1" + val + _NF.state_bytes[36:])
        return dataclasses.replace(cell, slots=tuple(slots), **kw)

    def _build_cell_typed(self, op: dict, atoms) -> Optional[V.Cell]:
        e = op.get("edges", {})
        kind = op["kind"]
        kw = {}
        for mname in ("relies", "attests", "supersedes", "retires", "invalidates"):
            ids = self._ref(e.get(mname, []))
            if ids:
                kw[f"h_{mname}"] = self._hv(atoms, ids)
        if "h_supersedes" in kw or "h_retires" in kw:
            kw["h_loss"] = _put(atoms, V.atom_utf8(f"loss {op['h']}"))
        name = _put(atoms, V.atom_utf8(op["name"]))
        text = _put(atoms, V.atom_utf8(f"{kind} {op['h']}"))
        if kind == "schema":  # custom schema cell: H_EMPTY payload and edges, one utf8 field
            return V.Cell(h_schema=V.H_META_SCHEMA, h_slot_name=name, h_payload=V.H_EMPTY,
                          slots=(_put(atoms, V.atom_utf8("note:utf8")),))
        if kind == "custom":  # an instance of a custom schema
            if op["schema"] not in self.ids:
                return None
            return V.Cell(h_schema=self.ids[op["schema"]], h_slot_name=name, h_payload=text, slots=(text,), **kw)
        sch = V.H_SCHEMA[kind]
        if kind == "axiom":
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=text, **kw)
        if kind == "computation":
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=COMP[op["comp"]], **kw)
        if kind == "checkpoint":
            comp, state, credit, spent, peak, outc, actions = CKPT_VARIANTS[op["variant"]]
            u = lambda n: _put(atoms, V.atom_u64(n))  # noqa: E731
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=_put(atoms, state),
                          slots=(COMP[comp], u(credit), u(spent), u(peak), _put(atoms, V.atom_utf8(outc)), u(actions)), **kw)
        if kind == "cycle_witness":
            spent, actions, cost = CYCLE_VARIANTS[op["variant"]]
            u = lambda n: _put(atoms, V.atom_u64(n))  # noqa: E731
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=_put(atoms, _MM_ENTRY),
                          slots=(COMP["cycle"], u(spent), u(actions), u(cost)), **kw)
        if kind in ("contract", "question"):
            pol = self._pol(atoms, op["pol"][0], op["pol"][1]) if op.get("pol") else V.H_EMPTY
            if kind == "question":
                return V.Cell(h_schema=sch, h_slot_name=name, h_payload=text, slots=(V.H_SCHEMA["axiom"], pol), **kw)
            tier = V.H_PROVISIONAL if op["tier"] == "provisional" else V.H_OWNER
            req = COMP[op["req"]] if op.get("req") else V.H_EMPTY
            exp = self.ids.get(op["exp"][5:]) if op["exp"].startswith("cell:") else EXP[op["exp"]]
            if exp is None:
                return None
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=text, slots=(tier, req, exp, pol), **kw)
        if kind == "verdict":
            if op["target"] not in self.ids:
                return None
            ck = self.ids.get(op.get("ckpt")) or V.H_EMPTY
            code = {"ATTESTED": V.H_ATTESTED, "REPLAYED": V.H_REPLAYED, "INVALID": V.H_VERDICT_INVALID}[op["code"]]
            vid = _put(atoms, V.atom_utf8(SR.VERIFIER_ID if op.get("vid", "sr") == "sr" else "other-verifier"))
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=self.ids[op["target"]], slots=(ck, code, vid), **kw)
        if kind == "acceptance":
            if op["target"] not in self.ids or op["fscope"] not in self.ids:
                return None
            return V.Cell(h_schema=sch, h_slot_name=name, h_payload=self.ids[op["target"]],
                          slots=(_put(atoms, V.atom_utf8(op["peer"])), self.ids[op["fscope"]]), **kw)
        raise ValueError(kind)


# ---------------------------------------------------------------------------
# Generator: proposes the next commit from the interpreter's current state
# ---------------------------------------------------------------------------
class Gen:
    def __init__(self, rng: random.Random, v2: bool = False):
        self.r = rng
        # I13's draws: their own stream, so a seed writes around them the program it always did
        self.r_i13 = random.Random(repr(rng.getstate()[1][:4]))
        self.v2 = v2  # draws of the v2-only variants are made only then: a v1 seed writes the program it always did
        self.n = 0
        self.pending: List = []  # follow-up commits of a macro: callables it -> ops, so signers track rotations

    def h(self) -> str:
        self.n += 1
        return f"h{self.n}"

    def subset(self, xs, lo=1):
        xs = list(xs)
        if not xs:
            return []
        k = self.r.randint(min(lo, len(xs)), len(xs))
        return sorted(self.r.sample(xs, k))

    def genesis(self) -> List[dict]:
        adm = self.subset(LOCAL_KEYS)
        acc = self.subset(LOCAL_KEYS)
        adm_thr = self.r.randint(1, len(adm))
        return [{"op": "genesis", "h": self.h(), "adm": adm, "adm_thr": adm_thr, "acc": acc,
                 "acc_thr": self.r.randint(1, len(acc)), "signers": sorted(self.r.sample(adm, adm_thr))}]

    def signers(self, it: Interp, acceptance=False, origin=SCOPE, fscope=None) -> List[int]:
        if origin == SCOPE:
            adm, acc = it.roster()
            pool = sorted(set(adm) | set(acc)) if acceptance else adm
        else:
            pool = it.meta[fscope]["adm"]
        out = self.subset(pool)
        if self.r.random() < 0.05:
            out = sorted(set(out) | {self.r.randrange(STRANGERS[0])})
        return out

    def handles(self, it: Interp, pred=lambda h, m: True) -> List[str]:
        return [h for h, m in it.meta.items() if pred(h, m)]

    def pick(self, xs, p=1.0, k=1):
        if not xs or self.r.random() > p:
            return []
        return self.r.sample(xs, min(k, len(xs)))

    def local_cell(self, it: Interp, kind: Optional[str] = None) -> Optional[dict]:
        r = self.r
        kind = kind or r.choice(["axiom"] * 5 + ["contract"] * 2 + ["verdict"] * 3 + ["computation"] * 2 + ["checkpoint"] * 3
                                + ["question", "acceptance", "acceptance", "schema", "custom"])
        h = self.h()
        if kind == "schema":  # unique name, no edges; signed by a random subset, so late seals may latch it
            return {"op": "cell", "h": h, "origin": SCOPE, "kind": kind, "name": f"{SCOPE}/sch.u{h}", "edges": {},
                    "signers": self.signers(it)}
        op = {"op": "cell", "h": h, "origin": SCOPE, "kind": kind, "edges": {}}
        allh = self.handles(it, lambda hh, m: m["kind"] != "scope")
        same_kind_local = lambda hh, m: m["origin"] == SCOPE and m["kind"] == kind  # noqa: E731
        # Name: shared pool (rebinding pressure) or fresh
        if r.random() < 0.55:
            op["name"] = f"{SCOPE}/{kind}.{r.randint(0, 1)}"
        else:
            op["name"] = f"{SCOPE}/{kind}.u{h}"
        peers_same_name = [hh for hh in self.handles(it, same_kind_local) if it.meta[hh]["name"] == op["name"]]
        any_same_name = [hh for hh, m in it.meta.items() if m["origin"] == SCOPE and m["name"] == op["name"]]
        if any_same_name and not peers_same_name:
            op["name"] = f"{SCOPE}/{kind}.u{h}"
        elif peers_same_name:
            mode = r.random()
            if mode < 0.55:
                op["edges"]["supersedes"] = [peers_same_name[-1]]
            elif mode < 0.75:
                op["edges"]["supersedes"] = [r.choice(peers_same_name)]
            elif mode < 0.9:
                op["edges"]["supersedes"] = list(peers_same_name)
            elif mode < 0.95:
                op["edges"]["retires"] = [r.choice(peers_same_name)]
        op["edges"]["relies"] = self.pick(allh, 0.4, r.randint(1, 2))
        if r.random() < 0.12:
            op["edges"]["retires"] = op["edges"].get("retires", []) + self.pick(allh)
        if r.random() < 0.12:
            op["edges"]["invalidates"] = self.pick(allh)
        if r.random() < 0.08:  # arbitrary same-kind supersedes (cross-name)
            op["edges"]["supersedes"] = op["edges"].get("supersedes", []) + self.pick(self.handles(it, lambda hh, m: m["kind"] == kind))
        if kind == "computation":
            op["comp"] = r.choice(["honest", "fake"])
        elif kind == "checkpoint":
            op["variant"] = r.choice(list(CKPT_VARIANTS))
            comp = CKPT_VARIANTS[op["variant"]][0]
            parents = self.handles(it, lambda hh, m: m["kind"] == "checkpoint")
            if parents and r.random() < 0.5:
                op["edges"]["relies"] = op["edges"]["relies"] + [r.choice(parents)]
            comps = self.handles(it, lambda hh, m: m["kind"] == "computation" and m.get("comp") == comp)
            if comps and r.random() < 0.5:
                op["edges"]["relies"] = op["edges"]["relies"] + [r.choice(comps)]
        elif kind in ("contract", "question"):
            op["pol"] = None
            if r.random() < 0.4:
                adm, _ = it.roster()
                keys = self.subset(adm)
                op["pol"] = [r.randint(1, len(keys)), keys]
            if kind == "contract":
                op["tier"] = r.choice(["provisional", "provisional", "owner"])
                op["req"] = r.choice([None, "honest", "honest", "fake"])
                op["exp"] = r.choice(["K", "K", "I", "EMPTY"])
                if op["req"]:
                    comps = self.handles(it, lambda hh, m: m["kind"] == "computation" and m.get("comp") == op["req"])
                    if not comps and r.random() < 0.9:
                        op["req"] = None
                    elif comps and r.random() < 0.95:
                        op["edges"]["relies"] = op["edges"]["relies"] + [r.choice(comps)]
        elif kind == "verdict":
            targets = self.handles(it, lambda hh, m: m["kind"] in ("contract",) or (m["kind"] != "scope" and r.random() < 0.05))
            if not targets:
                return None
            op["target"] = r.choice(targets)
            op["code"] = r.choice(["ATTESTED", "ATTESTED", "REPLAYED", "REPLAYED", "INVALID"])
            op["vid"] = "sr" if r.random() < 0.85 else "other"
            ckpts = self.handles(it, lambda hh, m: m["kind"] == "checkpoint")
            if op["code"] != "ATTESTED" and ckpts and r.random() < 0.85:
                op["ckpt"] = r.choice(ckpts)
                op["edges"]["relies"] = op["edges"]["relies"] + [op["ckpt"]]
            if it.meta[op["target"]]["kind"] in ("contract", "question") and r.random() < 0.9:
                op["edges"]["attests"] = [op["target"]]
            if op["code"] == "INVALID" and r.random() < 0.6:
                op["edges"]["invalidates"] = [op["target"]]
        elif kind == "custom":
            schemas = self.handles(it, lambda hh, m: m["kind"] == "schema")
            if not schemas:
                return None
            op["schema"] = r.choice(schemas)
        elif kind == "acceptance":
            foreign = self.handles(it, lambda hh, m: m["origin"] != SCOPE and (m["kind"] != "scope" or r.random() < 0.3))
            if not foreign:
                return None
            op["target"] = r.choice(foreign)
            peer = it.meta[op["target"]]["origin"]
            fscopes = self.handles(it, lambda hh, m: m["kind"] == "scope" and m["origin"] == peer)
            if not fscopes:
                return None
            op["peer"] = peer
            op["fscope"] = r.choice(fscopes)
        if kind in ("contract", "question", "checkpoint") and r.random() < 0.06:
            op["bad"] = self.bad_slot(it, kind)
        if kind == "axiom":
            qs = self.handles(it, lambda hh, m: m["kind"] == "question")
            if qs and r.random() < 0.3:
                op["edges"]["attests"] = [r.choice(qs)]
        op["signers"] = self.signers(it, acceptance=(kind == "acceptance"))
        op["edges"] = {k: v for k, v in op["edges"].items() if v}
        return op

    def bad_slot(self, it: Interp, kind: str) -> dict:
        r = self.r
        slot = {"contract": r.choice([0, 3, 3]), "question": r.choice([0, 1]), "checkpoint": 0}[kind]
        cells = [hh for hh, m in it.meta.items() if m["kind"] != "scope"]
        vals = ["K", "utf8", "env"] + ([f"cell:{r.choice(cells)}"] if cells else [])
        return {"slot": slot, "val": r.choice(vals)}

    def foreign_cell(self, it: Interp) -> Optional[dict]:
        r = self.r
        fscopes = self.handles(it, lambda hh, m: m["kind"] == "scope" and m["origin"] != SCOPE)
        if not fscopes:
            return None
        fs = r.choice(fscopes)
        peer = it.meta[fs]["origin"]
        h = self.h()
        kind = r.choice(["axiom"] * 4 + ["verdict", "contract"])
        op = {"op": "cell", "h": h, "origin": peer, "kind": kind, "name": f"{peer}/{kind}.{h}", "ctx": fs, "edges": {}}
        same_peer = self.handles(it, lambda hh, m: m["origin"] == peer and m["kind"] != "scope")
        op["edges"]["relies"] = self.pick(same_peer, 0.6, r.randint(1, 2)) + self.pick(
            self.handles(it, lambda hh, m: m["kind"] != "scope"), 0.15)
        if r.random() < 0.1:
            op["edges"]["invalidates"] = self.pick(self.handles(it, lambda hh, m: m["kind"] != "scope"))
        if kind == "verdict":
            targets = self.handles(it, lambda hh, m: m["kind"] == "contract")
            if not targets:
                return None
            op["target"] = r.choice(targets)
            op["code"] = "ATTESTED"
            op["edges"]["attests"] = [op["target"]]
        if kind == "contract":
            op.update(tier=r.choice(["provisional", "owner"]), req=None, exp="EMPTY", pol=None)
            if r.random() < 0.3:
                op["bad"] = self.bad_slot(it, "contract")
        op["signers"] = self.signers(it, origin=peer, fscope=fs)
        op["edges"] = {k: v for k, v in op["edges"].items() if v}
        return op

    def fscope(self, it: Interp) -> dict:
        r = self.r
        peer = r.choice(PEERS)
        keys = self.subset([3, 4] + ([r.choice(LOCAL_KEYS)] if r.random() < 0.3 else []))
        thr = r.randint(1, len(keys))
        signers = sorted(r.sample(keys, thr if r.random() < 0.9 else max(0, thr - 1)))
        op = {"op": "fscope", "h": self.h(), "peer": peer, "keys": keys, "thr": thr, "signers": signers}
        if r.random() < 0.15:  # a foreign scope cell superseding some scope cell (local or foreign)
            op["edges"] = {"supersedes": self.pick(self.handles(it, lambda hh, m: m["kind"] == "scope"))}
        return op

    def rotate(self, it: Interp) -> dict:
        r = self.r
        adm_now, _ = it.roster()
        thr_now = it.meta[it.cur]["adm_thr"]
        adm = self.subset(LOCAL_KEYS + [5])
        acc = self.subset(LOCAL_KEYS + [5])
        signers = self.subset(adm_now, lo=min(len(adm_now), max(1, thr_now if r.random() < 0.8 else 1)))
        return {"op": "rotate", "h": self.h(), "adm": adm, "adm_thr": r.randint(1, len(adm)), "acc": acc,
                "acc_thr": r.randint(1, len(acc)), "signers": signers}

    def seal(self, it: Interp) -> Optional[dict]:
        r = self.r
        w = it.waiting
        if self.v2 and w and r.random() < 0.5:  # a removed admission key consents to the waiting rotation (4a)
            keys = [k for k in w["removed"] if k in it.meta[w["base"]]["adm"]]
            if keys:
                return {"op": "seal", "target": w["h"], "key": r.choice(keys), "ctx": w["base"]}
        if r.random() < 0.75:
            targets = self.handles(it, lambda hh, m: m["origin"] == SCOPE and m["kind"] != "scope")
            if not targets:
                return None
            t = r.choice(targets)
            adm, acc = it.roster()
            pool = sorted(set(adm) | set(acc)) if it.meta[t]["kind"] == "acceptance" else adm
            return {"op": "seal", "target": t, "key": r.choice(pool), "ctx": None}
        if r.random() < 0.6:  # late foreign co-signature
            targets = self.handles(it, lambda hh, m: m["origin"] != SCOPE and m["kind"] != "scope")
            if not targets:
                return None
            t = r.choice(targets)
            fss = self.handles(it, lambda hh, m: m["kind"] == "scope" and m["origin"] == it.meta[t]["origin"])
            fs = r.choice(fss)
            return {"op": "seal", "target": t, "key": r.choice(it.meta[fs]["adm"]), "ctx": fs}
        # Cross seal: a local roster key endorses a foreign cell (scope cells included) under the local scope
        targets = self.handles(it, lambda hh, m: m["origin"] != SCOPE)
        if not targets:
            return None
        adm, _ = it.roster()
        return {"op": "seal", "target": r.choice(targets), "key": r.choice(adm), "ctx": None}

    def bundle(self, it: Interp) -> List[dict]:
        """computation -> checkpoint lineage (or a cycle witness) -> contract -> REPLAYED/ATTESTED/INVALID verdicts in
        one commit."""
        r = self.r
        ops: List[dict] = []
        sig = lambda: self.signers(it)  # noqa: E731
        comp = r.choice(["honest", "honest", "fake", "cycle"])
        comps = self.handles(it, lambda hh, m: m["kind"] == "computation" and m.get("comp") == comp)
        if comps and r.random() < 0.6:
            hc = r.choice(comps)
        else:
            hc = self.h()
            ops.append({"op": "cell", "h": hc, "origin": SCOPE, "kind": "computation", "comp": comp,
                        "name": f"{SCOPE}/computation.u{hc}", "edges": {}, "signers": sig()})
        lineage = {"honest": [["h_nf"], ["h_paused0", "h_nf"], ["h_nf_claims_paused"], ["h_nf_wrong_actions"]],
                   "fake": [["i_nf"], ["f_big_paused", "f_big_nf"], ["f_big_paused", "f_big_nf"], ["f_big_nf"], ["f_small_nf"]]}
        lineage["cycle"] = [["true"], ["true"], ["big"], ["bad_cost"]]
        parent = None
        for variant in r.choice(lineage[comp]):
            hk = self.h()
            rel = [hc] + ([parent] if parent else [])
            kind = "cycle_witness" if comp == "cycle" else "checkpoint"
            ops.append({"op": "cell", "h": hk, "origin": SCOPE, "kind": kind, "variant": variant,
                        "name": f"{SCOPE}/{kind}.u{hk}", "edges": {"relies": rel}, "signers": sig()})
            parent = hk
        adm, _ = it.roster()
        pol = None
        if r.random() < 0.5:
            keys = self.subset(adm)
            pol = [r.randint(1, len(keys)), keys]
        hk_contract = self.h()
        exp = r.choice(["CYCLE", "CYCLE", "K"] if comp == "cycle" else ["K", "I", "K", "I", "CYCLE"])
        # a contract of another computation expecting H_CYCLE_PROVEN, answered by an earlier cycle witness of M M
        cws = self.handles(it, lambda hh, m: m["kind"] == "cycle_witness")
        if comp != "cycle" and exp == "CYCLE" and cws and r.random() < 0.7:
            parent = r.choice(cws)
        ops.append({"op": "cell", "h": hk_contract, "origin": SCOPE, "kind": "contract", "tier": r.choice(["provisional", "owner"]),
                    "req": comp, "exp": exp,
                    "pol": pol, "name": f"{SCOPE}/contract.u{hk_contract}",
                    "edges": {"relies": [hc]}, "signers": sig()})
        for _ in range(r.choice([1, 1, 2])):
            hv = self.h()
            code = r.choice(["REPLAYED", "REPLAYED", "REPLAYED", "INVALID"])
            ops.append({"op": "cell", "h": hv, "origin": SCOPE, "kind": "verdict", "target": hk_contract, "code": code,
                        "ckpt": parent, "vid": "sr", "name": f"{SCOPE}/verdict.u{hv}",
                        "edges": {"relies": [parent], "attests": [hk_contract]},
                        "signers": self.full(adm) if r.random() < 0.6 else sig()})
        return ops

    def attest_bundle(self, it: Interp) -> List[dict]:
        """contract without required_comp -> ATTESTED (sometimes INVALID, sometimes sealed by no policy key)
        verdicts; sometimes a foreign verdict under a peer scope sharing a policy key, accepted directly or through a
        newer cell of its peer, in the same or a later commit (I11 compares a client's Pass 3 with the lens)."""
        r = self.r
        adm, _ = it.roster()
        pol = None
        if r.random() < 0.5:
            keys = self.subset(adm)
            pol = [r.randint(1, len(keys)), keys]
        # I13: a key's INVALID beside an endorsement that holds the quorum
        dissent = len(adm) >= 2 and self.r_i13.random() < 0.3
        if dissent:
            pol = [1, sorted(adm)]
        hc = self.h()
        earlier = self.handles(it, lambda hh, m: m["kind"] == "contract" and m["origin"] == SCOPE)
        rests = {"relies": [self.r_i13.choice(earlier)]} if earlier and self.r_i13.random() < 0.4 else {}  # I13
        ops = [{"op": "cell", "h": hc, "origin": SCOPE, "kind": "contract", "tier": r.choice(["provisional", "owner"]),
                "req": None, "exp": "EMPTY", "pol": pol, "name": f"{SCOPE}/contract.u{hc}", "edges": rests,
                "signers": self.signers(it)}]
        if r.random() < 0.5:  # a foreign verdict, endorsed under a self-sealed peer scope sharing a policy key
            peer = r.choice(PEERS)
            keys = sorted({r.choice([3, 4]), r.choice(pol[1] if pol else adm)})
            thr = r.randint(1, len(keys))
            hf, hv, ha = self.h(), self.h(), self.h()
            foreign = [
                {"op": "fscope", "h": hf, "peer": peer, "keys": keys, "thr": thr,
                 "signers": sorted(r.sample(keys, thr if r.random() < 0.9 else thr - 1))},
                {"op": "cell", "h": hv, "origin": peer, "kind": "verdict", "target": hc, "code": "ATTESTED",
                 "vid": "sr", "name": f"{peer}/verdict.{hv}", "ctx": hf, "edges": {"attests": [hc]},
                 "signers": self.subset(keys)},
            ]
            target = hv
            if r.random() < 0.4:  # accept a newer cell of the same peer that relies on the verdict (hereditary)
                hy = self.h()
                foreign.append({"op": "cell", "h": hy, "origin": peer, "kind": "axiom", "name": f"{peer}/axiom.{hy}",
                                "ctx": hf, "edges": {"relies": [hv]}, "signers": self.subset(keys)})
                target = hy
            foreign += [
                {"op": "cell", "h": ha, "origin": SCOPE, "kind": "acceptance", "name": f"{SCOPE}/acceptance.{ha}",
                 "target": target, "peer": peer, "fscope": hf, "edges": {},
                 "signers": self.full(sorted(set(it.roster()[1]))) if r.random() < 0.85 else self.signers(it, True)},
            ]
            keys2 = sorted(set(pol[1] if pol else adm) - set(foreign[1]["signers"]))
            if self.v2 and keys2 and r.random() < 0.8:
                # a second scope of the peer, whose keys are the policy keys the verdict's first seals lack, seals the
                # verdict too and admits a newer peer contract that names the verdict in its `hash` slot
                # (expected_outcome) and relies on the first acceptance, so it follows the verdict under either
                # reading. v1 reads the hash as a reference, passing the second scope on to the verdict; v2 types it as
                # a value (I11 counts where the two readings decide Pass 3)
                hf2, hx, hax = self.h(), self.h(), self.h()
                foreign += [
                    {"op": "fscope", "h": hf2, "peer": peer, "keys": keys2, "thr": 1, "signers": keys2},
                    *({"op": "seal", "target": hv, "key": k, "ctx": hf2} for k in keys2),
                    {"op": "cell", "h": hx, "origin": peer, "kind": "contract", "tier": "provisional", "req": None,
                     "exp": f"cell:{hv}", "pol": None, "name": f"{peer}/contract.{hx}", "ctx": hf2,
                     "edges": {"relies": [ha]}, "signers": keys2},
                    {"op": "cell", "h": hax, "origin": SCOPE, "kind": "acceptance", "name": f"{SCOPE}/acceptance.{hax}",
                     "target": hx, "peer": peer, "fscope": hf2, "edges": {},
                     "signers": self.full(sorted(set(it.roster()[1])))},
                ]
            if r.random() < 0.5:
                ops += foreign
            else:
                self.pending.append(lambda it2, f=foreign: f)
        if dissent:
            for code, signers in (("ATTESTED", self.full(adm)), ("INVALID", [self.r_i13.choice(adm)])):
                hv = self.h()
                ops.append({"op": "cell", "h": hv, "origin": SCOPE, "kind": "verdict", "target": hc, "code": code,
                            "vid": "sr", "name": f"{SCOPE}/verdict.u{hv}", "edges": {"attests": [hc]}, "signers": signers})
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            hv = self.h()
            ops.append({"op": "cell", "h": hv, "origin": SCOPE, "kind": "verdict", "target": hc,
                        "code": "INVALID" if r.random() < 0.2 else "ATTESTED",
                        "vid": "sr" if r.random() < 0.85 else "other", "name": f"{SCOPE}/verdict.u{hv}",
                        "edges": {"attests": [hc]} if r.random() < 0.9 else {},
                        "signers": self.full(adm) if r.random() < 0.6 else self.signers(it)})
            outside = [k for k in adm if pol and k not in pol[1]]
            if ops[-1]["code"] == "INVALID" and outside and r.random() < 0.6:
                ops[-1]["signers"] = outside  # sealed by no policy key: it must not block
        return ops

    def full(self, keys: List[int]) -> List[int]:
        return sorted(keys)

    def acc_chain(self, it: Interp) -> List[dict]:
        """D <- A0 accepts X0 <- A1 accepts X1 ... (mixed peers, cross-peer relies); later D is withdrawn."""
        r = self.r
        ops: List[dict] = []
        adm, acc = it.roster()
        fs_of: Dict[str, str] = {}
        for peer in PEERS:
            have = self.handles(it, lambda hh, m: m["kind"] == "scope" and m["origin"] == peer)
            if have:
                fs_of[peer] = r.choice(have)
            else:
                f = self.fscope(it)
                f.update(peer=peer, signers=sorted(r.sample(f["keys"], f["thr"])))
                f.pop("edges", None)
                ops.append(f)
                fs_of[peer] = f["h"]
                it_keys = f["keys"]
                fs_of[peer + "#keys"] = it_keys
        hd = self.h()
        ops.append({"op": "cell", "h": hd, "origin": SCOPE, "kind": "axiom", "name": f"{SCOPE}/axiom.d{hd}", "edges": {},
                    "signers": self.subset(adm)})
        prev_x = None
        for i in range(r.randint(3, 6)):
            peer = r.choice(PEERS)
            fs = fs_of[peer]
            keys = fs_of.get(peer + "#keys") or it.meta[fs]["adm"]
            hx = self.h()
            rel = [prev_x] if prev_x and r.random() < 0.6 else []
            ops.append({"op": "cell", "h": hx, "origin": peer, "kind": "axiom", "name": f"{peer}/axiom.{hx}", "ctx": fs,
                        "edges": {"relies": rel} if rel else {}, "signers": self.subset(keys)})
            ha = self.h()
            dep = hd if prev_x is None or r.random() < 0.1 else prev_x
            ops.append({"op": "cell", "h": ha, "origin": SCOPE, "kind": "acceptance", "name": f"{SCOPE}/acceptance.{ha}",
                        "target": hx, "peer": peer, "fscope": fs, "edges": {"relies": [dep]},
                        "signers": self.full(sorted(set(acc))) if r.random() < 0.85 else self.subset(acc)})
            prev_x = hx
        hr = self.h()
        edge = r.choice(["retires", "retires", "invalidates"])
        self.pending.append(lambda it2: [{"op": "cell", "h": hr, "origin": SCOPE, "kind": "axiom", "name": f"{SCOPE}/axiom.w{hr}",
                                          "edges": {edge: [hd]}, "signers": self.full(it2.roster()[0])}])
        return ops

    def rebind_chain(self, it: Interp) -> List[dict]:
        """V1 <- V2 <- V3 (+ maybe V4) under one name, then invalidate or retire one link."""
        r = self.r
        adm, _ = it.roster()
        name = f"{SCOPE}/axiom.c{self.n + 1}"
        hs = [self.h() for _ in range(r.randint(3, 4))]
        first = [{"op": "cell", "h": hs[0], "origin": SCOPE, "kind": "axiom", "name": name, "edges": {}, "signers": self.subset(adm)}]
        author = first[0]["signers"]
        for prev, h in zip(hs, hs[1:]):
            mode = r.random()

            def step(it2, prev=prev, h=h, mode=mode):
                adm2 = it2.roster()[0]
                if mode < 0.55:
                    sg = self.full(adm2)
                elif mode < 0.8:  # pending: one non-author key, then the author (or the rest) co-signs later
                    others = [k for k in adm2 if k not in author] or adm2
                    sg = [r.choice(others)]
                    self.pending.insert(r.randint(0, len(self.pending)), lambda it3: [
                        {"op": "seal", "target": h, "key": k, "ctx": None} for k in self.subset(it3.roster()[0])])
                else:
                    sg = self.subset(adm2)
                return [{"op": "cell", "h": h, "origin": SCOPE, "kind": "axiom", "name": name,
                         "edges": {"supersedes": [prev]}, "signers": sg}]
            self.pending.append(step)
        hx = self.h()
        edge = r.choice(["invalidates", "invalidates", "retires"])
        tgt = r.choice(hs[1:])
        self.pending.append(lambda it2: [{"op": "cell", "h": hx, "origin": SCOPE, "kind": "axiom", "name": f"{SCOPE}/axiom.x{hx}",
                                          "edges": {edge: [tgt]}, "signers": self.full(it2.roster()[0])}])
        return first

    def next_commit(self, it: Interp) -> List[dict]:
        r = self.r
        if self.pending and r.random() < 0.7:
            return self.pending.pop(0)(it)
        if self.v2 and it.waiting is None and r.random() < (0.3 if len(it.history) < 4 else 0.06):
            return [self.rotate(it)]  # early rotations, so a 16-commit wait can end within the sequence
        x = r.random()
        if x < 0.14:
            return self.bundle(it)
        if x < 0.24:
            return self.acc_chain(it)
        if x < 0.32:
            return self.rebind_chain(it)
        if x < 0.42:
            return self.attest_bundle(it)
        ops: List[dict] = []
        for _ in range(r.choice([1, 1, 2, 2, 3])):
            x = r.random()
            op = None
            if x < 0.45:
                op = self.local_cell(it)
            elif x < 0.6:
                op = self.foreign_cell(it) if r.random() < 0.7 else self.fscope(it)
            elif x < 0.67:
                op = self.fscope(it)
            elif x < 0.87:
                op = self.seal(it)
            elif x < 0.93:
                op = self.rotate(it)
            else:
                op = self.local_cell(it, "acceptance")
            if op is not None:
                ops.append(op)
        if sum(o["op"] == "rotate" for o in ops) > 1:
            ops = [o for o in ops if o["op"] != "rotate"] + [next(o for o in ops if o["op"] == "rotate")]
        return ops


# ---------------------------------------------------------------------------
# Oracles (written from VARS-1-SPEC.md §4, not from vars1.py)
# ---------------------------------------------------------------------------
def _origin(atoms, c: V.Cell) -> str:
    return V.parse_utf8(atoms[c.h_slot_name]).split("/", 1)[0]


def _items(atoms, h: bytes) -> List[bytes]:
    return [] if h == V.H_EMPTY else V.parse_hvec(atoms[h])


def _pol(atoms, h: bytes) -> Tuple[int, Set[bytes]]:
    thr, hv = V.parse_pol1(atoms[h])
    return thr, set(V.parse_hvec(atoms[hv]))


def oracle_edges(it: Interp, foreign_initial: bool = False) -> Set[Tuple[bytes, bytes, str]]:
    """Spec §4.1 latching rule 3 replayed over the interpreter's own commit log.

    Spec §4.1 defines InitialEndorsers(v) for local v only (here: empty for foreign v). `foreign_initial=True` instead
    uses vars1.py's reading (a foreign cell's birth endorsers under self-sealed scopes of its origin); it is used only
    to tell the known divergence class (i3_foreign_birth_signer_gets_local_author_eviction) from any other."""
    atoms = it.atoms
    latched: Set[Tuple[bytes, bytes, str]] = set()
    initial: Dict[bytes, Set[bytes]] = {}
    for rec in it.history:
        cells, s_id = rec["cells"], rec["scope"]
        s = cells[s_id]
        adm, acc = _pol(atoms, s.slots[0]), _pol(atoms, s.slots[1])

        def ends(u: bytes, pks: Set[bytes]) -> Set[bytes]:
            return {x.actor_pubkey for x in rec["seals"] if x.h_target == u and x.h_scope_ctx == s_id and x.actor_pubkey in pks}

        for v in rec["new"]:
            vc = cells[v]
            if v not in V.STD_SCHEMA_IDS and _origin(atoms, vc) == SCOPE:
                initial[v] = ends(v, acc[1] if vc.h_schema == V.H_SCHEMA["acceptance"] else adm[1])
            elif v not in V.STD_SCHEMA_IDS and foreign_initial:
                got: Set[bytes] = set()
                for fid, fc in cells.items():
                    if fc.h_schema != V.H_SCHEMA["scope"] or _origin(atoms, fc) != _origin(atoms, vc):
                        continue
                    fthr, fpks = _pol(atoms, fc.slots[0])
                    selfs = {x.actor_pubkey for x in rec["seals"] if x.h_target == fid and x.h_scope_ctx == fid and x.actor_pubkey in fpks}
                    if len(selfs) >= fthr:
                        got |= {x.actor_pubkey for x in rec["seals"] if x.h_target == v and x.h_scope_ctx == fid and x.actor_pubkey in fpks}
                initial[v] = got
        if rec.get("governs") is not None:  # 4a: authorized when it becomes governing (its quorum checked at admission)
            latched |= {(rec["governs"], vid, "supersedes") for vid in _items(atoms, cells[rec["governs"]].h_supersedes)}
        for wid, w in cells.items():
            if w.h_schema == V.H_META_SCHEMA:
                continue
            for kind, mh in (("invalidates", w.h_invalidates), ("retires", w.h_retires), ("supersedes", w.h_supersedes)):
                for vid in _items(atoms, mh):
                    if (wid, vid, kind) in latched or (kind == "supersedes" and wid == rec.get("waiting")):
                        continue
                    v = cells[vid]
                    sch = v.h_schema
                    if sch == V.H_SCHEMA["scope"] or (sch in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) and v.slots[0] == V.H_OWNER):
                        pol, author = adm, False
                    elif sch == V.H_SCHEMA["acceptance"]:
                        pol, author = acc, False
                    elif sch in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) and v.slots[0] == V.H_PROVISIONAL:
                        pol, author = (_pol(atoms, v.slots[3]) if v.slots[3] != V.H_EMPTY else adm), True
                    elif sch == V.H_SCHEMA["question"]:
                        pol, author = (_pol(atoms, v.slots[1]) if v.slots[1] != V.H_EMPTY else adm), True
                    else:
                        pol, author = adm, True
                    e = ends(wid, acc[1] if sch == V.H_SCHEMA["acceptance"] else adm[1])
                    ok = len(e & pol[1]) >= pol[0]
                    if not ok and kind != "invalidates" and author:
                        ok = bool(e & initial.get(vid, set()))
                    if ok:
                        latched.add((wid, vid, kind))
    return latched


def oracle_auth(it: Interp) -> Dict[str, Set[bytes]]:
    """Spec §4.1 latches 1, 2 and 4 replayed over the interpreter's own commit log (I3c).

    1. a local acceptance cell pinned to a self-sealed foreign scope whose Endorsers_i (seals under S_i by keys of
       S_i's acceptance policy) meet that policy is Authorized; 2. a local custom schema cell whose Endorsers_i (keys
       of S_i's admission policy) meet the admission policy is Authorized; 4. every governing scope is Authorized,
       and so is a local scope cell from its admission, also while it waits (4a: its quorum is checked then)."""
    atoms = it.atoms
    out: Dict[str, Set[bytes]] = {"acc": set(), "schema": set(V.STD_SCHEMA_IDS), "scope": set()}
    for rec in it.history:
        cells, s_id, seals = rec["cells"], rec["scope"], rec["seals"]
        out["scope"].add(s_id)
        out["scope"] |= {v for v in rec["new"]
                         if cells[v].h_schema == V.H_SCHEMA["scope"] and _origin(atoms, cells[v]) == SCOPE}
        s = cells[s_id]
        adm, acc = _pol(atoms, s.slots[0]), _pol(atoms, s.slots[1])

        def ends(u: bytes, pks: Set[bytes]) -> Set[bytes]:
            return {x.actor_pubkey for x in seals if x.h_target == u and x.h_scope_ctx == s_id and x.actor_pubkey in pks}

        def self_sealed(f: bytes) -> bool:
            fc = cells.get(f)
            if fc is None or fc.h_schema != V.H_SCHEMA["scope"] or _origin(atoms, fc) == SCOPE:
                return False
            thr, pks = _pol(atoms, fc.slots[0])
            return len({x.actor_pubkey for x in seals if x.h_target == f and x.h_scope_ctx == f and x.actor_pubkey in pks}) >= thr

        for cid, c in cells.items():
            if cid in V.STD_SCHEMA_IDS or _origin(atoms, c) != SCOPE:
                continue
            if c.h_schema == V.H_SCHEMA["acceptance"]:
                if self_sealed(c.slots[1]) and len(ends(cid, acc[1])) >= acc[0]:
                    out["acc"].add(cid)
            elif c.h_schema == V.H_META_SCHEMA:
                if len(ends(cid, adm[1])) >= adm[0]:
                    out["schema"].add(cid)
    if it.cur is not None:
        out["scope"].add(it.ids[it.cur])
    return out


def oracle_stale(atoms, cells: Dict[bytes, V.Cell], active: Dict[bytes, bool], latched_acc: Set[bytes],
                 value_refs: Optional[Dict[bytes, List[Tuple[int, bytes]]]] = None) -> Dict[bytes, bool]:
    """Spec §4.2 Pass 2 least fixed point, computed by chaotic iteration with no round cap and no topological order.
    A payload or slot is a reference as v1 reads it, or, with `value_refs` (the fold's reading by birth epoch under v2,
    RULES-V2.md §4), as listed there."""
    refs: Dict[bytes, Set[bytes]] = {}
    for u, c in cells.items():
        out = set()
        for mh in (c.h_relies, c.h_attests, c.h_supersedes, c.h_retires, c.h_invalidates):
            out.update(_items(atoms, mh))
        if value_refs is None:
            out.update(x for x in (c.h_payload, *c.slots) if x in cells)
        else:
            out.update(x for _, x in value_refs[u])
        out.discard(u)
        refs[u] = out
    children: Dict[bytes, Set[bytes]] = {u: set() for u in cells}
    for u, vs in refs.items():
        for v in vs:
            children[v].add(u)
    origin = {u: _origin(atoms, c) for u, c in cells.items()}
    foreign = {u for u in cells if u not in V.STD_SCHEMA_IDS and origin[u] != SCOPE}
    stale = {u: False for u in cells}
    while True:
        live: Dict[bytes, Set[bytes]] = {u: set() for u in cells}
        changed = True
        while changed:
            changed = False
            for x in foreign:
                new = set(live[x])
                for a in children[x]:
                    ac = cells[a]
                    if (active.get(a) and not stale[a] and ac.h_schema == V.H_SCHEMA["acceptance"]
                            and a in latched_acc and ac.h_payload == x):
                        new.add(ac.slots[1])
                    if origin[a] == origin[x] and a in foreign:
                        new |= live[a]
                if new != live[x]:
                    live[x] = new
                    changed = True
        nxt = {}
        for u, c in cells.items():
            if not active.get(u):
                nxt[u] = False
                continue
            dep = any(not active.get(d) or stale[d] for d in _items(atoms, c.h_relies))
            nxt[u] = dep or (u in foreign and not live[u])
        if nxt == stale:
            return stale
        stale = {u: stale[u] or nxt[u] for u in cells}


def oracle_cycle(cw: V.Cell, atoms) -> bool:
    """`sigma_resume.verify_cycle` called on the witness's fields directly, not through vars1.py."""
    root_doc = json.loads(atoms[cw.slots[0]])
    env_doc = json.loads(atoms[bytes.fromhex(root_doc["environment_id"])])
    env = SR.Environment([bytes.fromhex(h) for h in env_doc["hashes"]], atoms)
    witness = {"schema": SR.SCHEMA_CYCLE, "computation_id": cw.slots[0].hex(),
               "entry_spent_total": V.parse_u64(atoms[cw.slots[1]]), "entry_state_id": cw.h_payload.hex(),
               "cycle_action_count": V.parse_u64(atoms[cw.slots[2]]), "cycle_cost": V.parse_u64(atoms[cw.slots[3]])}
    return SR.verify_cycle((root_doc, cw.slots[0].hex()), env, witness) == "CYCLE_PROVEN"


def full_replay_term_hash(ck: V.Cell, atoms) -> Optional[bytes]:
    """Replay a checkpoint from its ComputationRoot in one advance (no parent trust). Returns its NF term_hash."""
    try:
        root = json.loads(atoms[ck.slots[0]].decode())
        envd = json.loads(atoms[bytes.fromhex(root["environment_id"])].decode())
        env = SR.Environment([bytes.fromhex(h) for h in envd["hashes"]], atoms)
        doc, sid, sb = SR.start(ck.slots[0].hex(), bytes.fromhex(root["input_term_hash"]))
        spent = V.parse_u64(atoms[ck.slots[2]])
        res = SR.advance(doc, sid, sb, env, spent, SR.G.VERIFIER_LIMITS, root["runtime_semantics_id"])
        if res.outcome != SR.NORMAL_FORM or res.state_bytes != atoms[ck.h_payload] or res.checkpoint["spent_total"] != spent:
            return None
        return V.sgs1_term_hash(res.state_bytes)[1]
    except Exception:  # noqa: BLE001
        return None


# ---------------------------------------------------------------------------
# Invariant checks on one admitted tip
# ---------------------------------------------------------------------------
EXEC_BIN = Path(__file__).resolve().parent / "proofs" / ".lake" / "build" / "bin" / "vars1exec"
_EXEC: Optional[subprocess.Popen] = None


def read_kernel_input(kernel_input: bytes) -> Tuple[bool, List[Tuple[int, List[int]]], List[Tuple], List[Tuple[int, ...]], int]:
    """The kernel input (VARS-1-SPEC.md §4.3; under v2, RULES-V2.md §3) read as `vars1exec` and `vars1fold` need it,
    without vars1.py: whether it is v2, the policies (threshold, key indices), the cells
    `(id, schema, payload, origin, birth, slots, edges, typed)` (`typed`, the v2 reference list as cell indices, is
    None under v1), the seals `(target, ctx, key, commit)`, and the commit count."""
    words = lambda off, k=1: struct.unpack_from(f"<{k}I", kernel_input, off)
    v2 = len(kernel_input) >= 4 and words(0)[0] == V.KERNEL2_MAGIC
    off = 4 if v2 else 0
    C, N, NK, P = words(off, 4); off += 16
    pols = []
    for _ in range(P):
        off += 32
        thr, m = words(off, 2); off += 8
        pols.append((thr, list(words(off, m)) if m else [])); off += 4 * m
    cells = []
    for _ in range(N):
        cid, schema, payload = (kernel_input[off + 32 * i: off + 32 * (i + 1)] for i in range(3)); off += 160
        origin, birth, K = words(off, 3); off += 12
        slots = [kernel_input[off + 32 * i: off + 32 * (i + 1)] for i in range(K)]; off += 32 * K
        if v2:
            off += 8  # the schema mask
        edges = []
        for _ in range(5):
            (cnt,) = words(off); off += 4
            edges.append(list(words(off, cnt)) if cnt else []); off += 4 * cnt
        typed = None
        if v2:
            (R,) = words(off); off += 4
            typed = [words(off + 8 * j + 4)[0] for j in range(R)]; off += 8 * R
        cells.append((cid, schema, payload, origin, birth, slots, edges, typed))
    (S,) = words(off); off += 4
    seals = [words(off + 16 * j, 4) for j in range(S)]
    return v2, pols, cells, seals, C


def exec_facts(kernel_input: bytes, kernel_output: bytes) -> Tuple[str, bytes]:
    """The facts line for `vars1exec` (proofs/Vars1/Exec.lean), read only from the kernel's own input and output:
    cell structure from the input, `Authorized` and per-edge authorization from the fold's output. A cell's references
    are its edges and, under v1, every payload or slot equal to a cell id; under v2, the input's typed list. Returns the
    line and the kernel's status bytes."""
    _v2, _pols, cells, _seals, _C = read_kernel_input(kernel_input)
    N = len(cells)
    index = {c[0]: i for i, c in enumerate(cells)}
    # `KernelRunner.run` returns the output after its length word: scope index, statuses, Authorized, edge latches
    status = kernel_output[4:4 + N]
    auth = kernel_output[4 + N:4 + 2 * N]
    flags = kernel_output[4 + 2 * N:]
    pos = 0
    parts = [str(N)]
    for i, (cid, schema, payload, origin, _birth, slots, edges, typed) in enumerate(cells):
        rel, _att, sup, ret, inv = edges
        latch = {}
        for kind, lst in (("inv", inv), ("ret", ret), ("sup", sup)):
            latch[kind] = [(d, flags[pos + j]) for j, d in enumerate(lst)]
            pos += len(lst)
        is_verdict = schema == V.H_SCHEMA["verdict"]
        pay = index.get(payload)
        by_value = [index[h] for h in (payload, *slots) if h in index] if typed is None else typed
        refs = sorted({*rel, *edges[1], *sup, *ret, *inv, *by_value})
        parts += [str(int(origin == 0 or cid in V.STD_SCHEMA_IDS)), str(int(schema == V.H_SCHEMA["acceptance"])),
                  str(int(is_verdict)), str(int(is_verdict and len(slots) > 1 and slots[1] == V.H_VERDICT_INVALID)),
                  str(origin), str(auth[i]), str(0 if pay is None else pay + 1),
                  str(len(rel)), *map(str, rel), str(len(refs)), *map(str, refs)]
        for kind in ("sup", "ret", "inv"):
            parts.append(str(len(latch[kind])))
            for d, a in latch[kind]:
                parts += [str(d), str(a)]
    return " ".join(parts), bytes(status)


def exec_statuses(line: str) -> List[int]:
    global _EXEC
    if _EXEC is None:
        if not EXEC_BIN.exists():
            raise RuntimeError("build the executable lens first: cd proofs && lake build vars1exec")
        _EXEC = subprocess.Popen([str(EXEC_BIN)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    _EXEC.stdin.write(line + "\n")
    _EXEC.stdin.flush()
    out = _EXEC.stdout.readline().strip()
    if out == "E" or not out:
        raise RuntimeError(f"vars1exec rejected the facts line ({out or 'no output'})")
    return [int(x) for x in out.split()]


def _encode_frame_facts(T) -> Tuple[List[bytes], Dict[bytes, int], List[int]]:
    order = sorted(T.cells)
    cidx = {cid: i for i, cid in enumerate(order)}
    named_keys = sorted({n for cid in order for n in [FR.named_slot(V, T.cells[cid])] if n is not None})
    nk_idx = {n: i for i, n in enumerate(named_keys)}
    rules_map: Dict[bytes, int] = {}
    rule_id = lambda h: rules_map.setdefault(h, len(rules_map))
    enc = lambda xs: [len(xs), *xs]
    parts = [
        len(order), len(named_keys), rule_id(T.cells[T.governing].slots[2]),
        int(T.waiting is not None), int(bool(T.waiting and T.waiting[2])),
    ]
    for cid in order:
        c = T.cells[cid]
        is_eval = FR.evaluated(V, c)
        is_verdict = int(c.h_schema == V.H_SCHEMA["verdict"])
        ns = FR.named_slot(V, c)
        parts.extend([
            int(T.is_local(cid)),
            int(is_eval),
            is_verdict,
            int(c.h_schema in (V.H_META_SCHEMA, V.H_SCHEMA["acceptance"], V.H_SCHEMA["scope"])),
            int(FR.own_policy(V, c) != V.H_EMPTY) if is_eval else 0,
            *enc([cidx[t] for t in T.hv(c.h_attests) if t in cidx]),
            (cidx[c.h_payload] + 1) if (is_verdict and c.h_payload in cidx) else 0,
            (nk_idx[ns] + 1) if ns is not None else 0,
            (cidx[ns] + 1) if (ns is not None and ns in cidx) else 0,
            *enc([cidx[r] for r in T.hv(c.h_relies) if r in cidx]),
            *enc([cidx[t] for field in FR.EVICT for t in T.hv(getattr(c, field)) if t in cidx]),
            *enc([cidx[x] for x in T.hv(c.h_supersedes) if x in cidx]),
        ])
    return order, cidx, parts


def _encode_delta_facts(T, cidx: Dict[bytes, int], new_atoms, new_cells, new_seals) -> List[int]:
    hv = lambda h: [] if h == V.H_EMPTY else V.parse_hvec(
        new_atoms[h] if h in new_atoms else T.atoms[h], require_sorted=True)
    rules = T.cells[T.governing].slots[2]
    rules_chg = any(c.h_schema == V.H_SCHEMA["scope"] and c.slots[2] != rules for c in new_cells.values())
    fb_scope = any(c.h_schema == V.H_SCHEMA["scope"] and c.slots[2] == rules for c in new_cells.values())
    evicts, attests, payloads, named_cells, seals = [], [], [], [], []
    for cid in sorted(new_cells):
        c = new_cells[cid]
        for field in FR.EVICT:
            evicts.extend(cidx[t] for t in hv(getattr(c, field)) if t in cidx)
        attests.extend(cidx[t] for t in hv(c.h_attests) if t in cidx)
        if c.h_schema == V.H_SCHEMA["verdict"]:
            if c.h_payload in cidx:
                payloads.append(cidx[c.h_payload])
            ns = FR.named_slot(V, c)
            if ns is not None and ns in cidx:
                named_cells.append(cidx[ns])
    for sid in sorted(new_seals):
        s = new_seals[sid]
        if s.h_target in cidx:
            seals.append(cidx[s.h_target])
    enc = lambda xs: [len(xs), *xs]
    return [int(rules_chg), int(fb_scope), *enc(evicts), *enc(attests), *enc(payloads), *enc(named_cells), *enc(seals)]


def _parse_len_list(nums: List[int], pos: int, order: List[bytes]) -> Tuple[List[bytes], int]:
    k = nums[pos]; pos += 1
    return sorted(order[nums[pos + i]] for i in range(k)), pos + k


def lean_frame_delta_checks(repo, scope: str, tip: str, prev_tips: List) -> List[Tuple[str, str]]:
    T = FR.Tip(V, repo, scope, tip)
    order, cidx, fparts = _encode_frame_facts(T)
    subjects = [cid for cid, c in T.cells.items() if FR.evaluated(V, c)]
    out: List[Tuple[str, str]] = []
    frames: Dict[Tuple[bytes, bool], dict] = {}
    for gr in (False, True):
        for d in subjects:
            nums = exec_statuses(" ".join(["FR", *(str(x) for x in fparts), str(int(gr)), str(cidx[d])]))
            ln = {"covered": bool(nums[0])}
            pos = 1
            for name in ("read", "guard", "judges", "named", "sources", "evaluated", "watch", "fallback"):
                ln[name], pos = _parse_len_list(nums, pos, order)
            py = FR.frame(T, d, gr)
            frames[(d, gr)] = py
            bad = [k for k in ln if ln[k] != py[k]]
            if bad:
                out.append(("I15", f"FR mismatch on {bad} for {d.hex()[:8]} gr={gr}"))
                return out
    if prev_tips:
        T_prev, prev_order, prev_cidx, prev_fparts, prev_frames = prev_tips[-1]
        atoms, cells, seals = FR.delta(T_prev, tip)
        dp = _encode_delta_facts(T_prev, prev_cidx, atoms, cells, seals)
        prev_subs = [cid for cid, c in T_prev.cells.items() if FR.evaluated(V, c)]
        memo: dict = {}
        for gr in (False, True):
            nums = exec_statuses(" ".join(["DL", *(str(x) for x in prev_fparts), str(int(gr)), *(str(x) for x in dp)]))
            ln_dirty = set(_parse_len_list(nums, 0, prev_order)[0])
            py_dirty = DX.dirty(DX.Up(T_prev, gr), atoms, cells, seals)
            if ln_dirty != py_dirty:
                out.append(("I15", f"DL mismatch vs dirty gr={gr}"))
                return out
            for d in prev_subs:
                touched = FR.touches(T_prev, prev_frames[(d, gr)], atoms, cells, seals, memo) is not None
                if (d in ln_dirty) != touched:
                    out.append(("I15", f"DL/touches duality mismatch for {d.hex()[:8]} gr={gr}"))
                    return out
    prev_tips.append((T, order, cidx, fparts, frames))
    return out


_P3_SCHEMA_CODES = {
    V.H_SCHEMA["scope"]: 0,
    V.H_SCHEMA["acceptance"]: 1,
    V.H_SCHEMA["contract"]: 2,
    V.H_SCHEMA["decision"]: 3,
    V.H_SCHEMA["question"]: 4,
    V.H_SCHEMA["verdict"]: 5,
    V.H_META_SCHEMA: 6,
    V.H_SCHEMA["checkpoint"]: 7,
    V.H_SCHEMA["cycle_witness"]: 8,
    V.H_SCHEMA["computation"]: 9,
    V.H_SCHEMA["axiom"]: 10,
    V.H_SCHEMA["projection"]: 12,
}


def _schema_code(schema: bytes, custom: Dict[bytes, int]) -> int:
    """The code `vars1exec` reads for a schema: a standard one's own, or one from 13 up for each other schema of the
    line (`Schema.other`), so that an answer of one custom schema is not read as an answer of another."""
    return _P3_SCHEMA_CODES[schema] if schema in _P3_SCHEMA_CODES else custom.setdefault(schema, 13 + len(custom))


def exec_facts_pass3(kernel_input: bytes, kernel_output: bytes,
                     replay_ok: Sequence[Tuple[int, int]] = ()) -> Tuple[str, bytes]:
    """The Pass 3 + Grounded facts line (`P3 ...`) for `vars1exec` (`proofs/Vars1/ExecPass3.lean`), built from
    `kernel_input`, `kernel_output`, and optional verified Book I replay `(witness_idx, target_idx)` pairs."""
    v2, pols, cells, seals, _C = read_kernel_input(kernel_input)
    N = len(cells)
    index = {c[0]: i for i, c in enumerate(cells)}
    pol_ix: Dict[bytes, int] = {}
    words = lambda off, k=1: struct.unpack_from(f"<{k}I", kernel_input, off)
    off = 4 if v2 else 0
    P = words(off + 12)[0]; off += 16
    for i in range(P):
        pol_ix[kernel_input[off:off + 32]] = i
        off += 40 + 4 * words(off + 36)[0]

    scope_tip = struct.unpack_from("<I", kernel_output, 0)[0]
    status = kernel_output[4:4 + N]
    auth = kernel_output[4 + N:4 + 2 * N]
    flags = kernel_output[4 + 2 * N:]
    pos = 0
    verifier_ix: Dict[bytes, int] = {}
    custom: Dict[bytes, int] = {}
    parts = ["P3", str(N), str(len(pols)), str(len(seals)), str(scope_tip), str(len(replay_ok))]
    for thr, keys in pols:
        parts += [str(thr), str(len(keys)), *map(str, keys)]
    for i, (cid, schema, payload, origin, _birth, slots, edges, typed) in enumerate(cells):
        rel, att, sup, ret, inv = edges
        latch = {}
        for kind, lst in (("inv", inv), ("ret", ret), ("sup", sup)):
            latch[kind] = [(d, flags[pos + j]) for j, d in enumerate(lst)]
            pos += len(lst)
        is_verdict = schema == V.H_SCHEMA["verdict"]
        pay = index.get(payload)
        by_value = [index[h] for h in (payload, *slots) if h in index] if typed is None else typed
        refs = sorted({*rel, *att, *sup, *ret, *inv, *by_value})
        parts += [str(int(origin == 0 or cid in V.STD_SCHEMA_IDS)), str(int(schema == V.H_SCHEMA["acceptance"])),
                  str(int(is_verdict)), str(int(is_verdict and len(slots) > 1 and slots[1] == V.H_VERDICT_INVALID)),
                  str(origin), str(auth[i]), str(0 if pay is None else pay + 1),
                  str(len(rel)), *map(str, rel), str(len(refs)), *map(str, refs)]
        for kind in ("sup", "ret", "inv"):
            parts.append(str(len(latch[kind])))
            for d, a in latch[kind]:
                parts += [str(d), str(a)]

        sc = _schema_code(schema, custom)
        cpol_hash: Optional[bytes] = None
        if sc in (2, 3) and len(slots) > 3 and slots[3] != V.H_EMPTY:
            cpol_hash = slots[3]
        elif sc == 4 and len(slots) > 1 and slots[1] != V.H_EMPTY:
            cpol_hash = slots[1]
        elif sc == 12 and len(slots) > 4:
            cpol_hash = slots[4]
        custom_pol_enc = 0 if cpol_hash is None else pol_ix.get(cpol_hash, len(pols)) + 1
        pol0_enc = pol_ix.get(slots[0], len(pols)) if sc == 0 and slots else 0
        acc_scope_idx = index.get(slots[1]) if sc == 1 and len(slots) > 1 else None
        acc_scope_enc = 0 if acc_scope_idx is None else acc_scope_idx + 1
        req_flag = int(sc in (2, 3) and len(slots) > 1 and slots[1] != V.H_EMPTY)
        exp_sc = _schema_code(slots[0], custom) if sc == 4 and slots else 11
        attested = int(is_verdict and len(slots) > 1 and slots[1] == V.H_ATTESTED)
        replayed = int(is_verdict and len(slots) > 1 and slots[1] == V.H_REPLAYED)
        wit_enc = 0
        if is_verdict and len(slots) > 0 and slots[0] != V.H_EMPTY:
            wit_enc = (index[slots[0]] + 1) if slots[0] in index else (N + 1)
        ver_enc = verifier_ix.setdefault(slots[2], len(verifier_ix)) if is_verdict and len(slots) > 2 else 0
        parts += [str(sc), str(custom_pol_enc), str(pol0_enc), str(acc_scope_enc),
                  str(req_flag), str(exp_sc), str(attested), str(replayed),
                  str(wit_enc), str(ver_enc), str(len(att)), *map(str, att)]
    for t, ctx, k, _commit in seals:
        parts += [str(t), str(ctx), str(k)]
    for c_idx, v_idx in replay_ok:
        parts += [str(c_idx), str(v_idx)]
    return " ".join(parts), bytes(status)


def exec_facts_cut(repo, scope: str, cid: bytes, at: Optional[str] = None) -> Tuple[str, List[bytes]]:
    """The Cut/Gain Power oracle line (`CT ...`) for `vars1exec` (`proofs/Vars1/ExecCut.lean`), built from the
    kernel input/output at `(scope, at)` plus `CutMeta` (`target`, `admPol`, `accPol`, `roster`, `ownerPol`,
    `initial_endorsers`). Returns `(line, sorted_keys)`."""
    tip = repo.ref_commit(scope) if at is None else at
    lens = repo.lens(scope, at=tip)
    ki_bytes = lens["kernel_input"]
    ko_bytes = kernel_runner(lens["rules"]).run(ki_bytes)
    encoding = V.KNOWN_RULES[lens["rules"]]
    ki = V.parse_kernel_input(ki_bytes, encoding)
    rok = compute_replay_ok(ki, lens)
    p3_line, _ = exec_facts_pass3(ki_bytes, ko_bytes, rok)
    assert p3_line.startswith("P3 ")
    v2, _pols_arr, kcells, _seals, _C = read_kernel_input(ki_bytes)
    words = lambda off, k=1: struct.unpack_from(f"<{k}I", ki_bytes, off)
    off = 4 if v2 else 0
    _C0, N, NK, P = words(off, 4); off += 16
    pol_ix: Dict[bytes, int] = {}
    for i in range(P):
        pol_ix[ki_bytes[off:off + 32]] = i
        off += 40 + 4 * words(off + 36)[0]
    atoms_all: Dict[bytes, bytes] = {}
    seals_all: Dict[bytes, object] = {}
    for d_atoms, _d_cells, d_seals in repo.chain_deltas(repo.commit_chain(tip)):
        atoms_all.update(d_atoms)
        seals_all.update(d_seals)
    pols_map = {}
    for h, raw_atom in atoms_all.items():
        if raw_atom[:4] == b"POL1":
            got = V.strong_pol1(raw_atom, atoms_all)
            if got is not None:
                pols_map[h] = got
    keys = sorted({pk for _, pks in pols_map.values() for pk in pks} | {s.actor_pubkey for s in seals_all.values()})
    assert len(keys) == NK, (len(keys), NK)
    key_ix = {k: i for i, k in enumerate(keys)}
    cells_map, s_id = lens["cells"], lens["scope"]
    sc_cell = cells_map[s_id]
    pol_keys_of = lambda h: set(V.parse_hvec(atoms_all[V.parse_pol1(atoms_all[h])[1]], require_sorted=True))
    adm_keys = pol_keys_of(sc_cell.slots[0])
    acc_keys = pol_keys_of(sc_cell.slots[1])
    adm_pol_ix = pol_ix[sc_cell.slots[0]]
    acc_pol_ix = pol_ix[sc_cell.slots[1]]
    roster_keys = sorted({key_ix[k] for k in (adm_keys | acc_keys) if k in key_ix})
    idx_by_cid = {c[0]: i for i, c in enumerate(kcells)}
    meta_parts = [str(idx_by_cid[cid]), str(adm_pol_ix), str(acc_pol_ix), str(len(roster_keys)), *map(str, roster_keys)]
    for c_id, schema, _payload, _origin, _birth, slots, _edges, _typed in kcells:
        sc = _P3_SCHEMA_CODES.get(schema, 11)
        owner_pol = int(sc in (2, 3) and len(slots) > 0 and slots[0] == V.H_OWNER)
        init_keys = sorted(key_ix[k] for k in lens["initial_endorsers"].get(c_id, ()) if k in key_ix)
        meta_parts += [str(owner_pol), str(len(init_keys)), *map(str, init_keys)]
    return f"CT {p3_line[3:]} {' '.join(meta_parts)}", keys


def _parse_ct_coalitions(nums: List[int], pos: int, keys: List[bytes]) -> Tuple[List[List[str]], int]:
    cnt = nums[pos]; pos += 1
    out: List[List[str]] = []
    for _ in range(cnt):
        m = nums[pos]; pos += 1
        out.append(sorted(keys[nums[pos + i]].hex() for i in range(m)))
        pos += m
    return sorted(out), pos


def lean_cut_power(repo, scope: str, cid: bytes, at: Optional[str] = None) -> Dict[str, object]:
    """Decode `vars1exec` `"CT"` output for `(scope, cid, at)` into `{grounded, lose, gain}`."""
    line, keys = exec_facts_cut(repo, scope, cid, at=at)
    nums = exec_statuses(line)
    grd = bool(nums[0])
    lose, pos = _parse_ct_coalitions(nums, 1, keys)
    gain, pos = _parse_ct_coalitions(nums, pos, keys)
    assert pos == len(nums), (pos, len(nums), nums)
    return {"grounded": grd, "lose": lose, "gain": gain}


_PIVOT_ACT_CODES = {"attest": 0, "withdraw": 1, "witness": 2, "cosign": 3, "other": 4}
_MINDS_CHAIN_MOD = None


def _minds_chain():
    global _MINDS_CHAIN_MOD
    if _MINDS_CHAIN_MOD is None:
        _MINDS_CHAIN_MOD = _load_witness_mod("_props_minds_chain", "tools/minds_chain.py")
    return _MINDS_CHAIN_MOD


def exec_facts_pivot(repo, scope: str, acts: Sequence[Dict[str, object]],
                     at: Optional[str] = None) -> Tuple[str, List[bytes]]:
    """The Pivot / Next-Act oracle line (`PV ...`) for `vars1exec` (`proofs/Vars1/ExecPivot.lean`), built from
    the kernel input/output at `(scope, at)` plus `<actCount> [<kind> <key> <target> <vid>]...`."""
    tip = repo.ref_commit(scope) if at is None else at
    lens = repo.lens(scope, at=tip)
    ki_bytes = lens["kernel_input"]
    ko_bytes = kernel_runner(lens["rules"]).run(ki_bytes)
    encoding = V.KNOWN_RULES[lens["rules"]]
    ki = V.parse_kernel_input(ki_bytes, encoding)
    rok = compute_replay_ok(ki, lens)
    p3_line, _ = exec_facts_pass3(ki_bytes, ko_bytes, rok)
    assert p3_line.startswith("P3 ")
    v2, _pols_arr, kcells, _seals, _C = read_kernel_input(ki_bytes)
    words = lambda off, k=1: struct.unpack_from(f"<{k}I", ki_bytes, off)
    off = 4 if v2 else 0
    _C0, N, NK, P = words(off, 4); off += 16
    for _ in range(P):
        off += 40 + 4 * words(off + 36)[0]
    atoms_all: Dict[bytes, bytes] = {}
    seals_all: Dict[bytes, object] = {}
    for d_atoms, _d_cells, d_seals in repo.chain_deltas(repo.commit_chain(tip)):
        atoms_all.update(d_atoms)
        seals_all.update(d_seals)
    pols_map = {}
    for h, raw_atom in atoms_all.items():
        if raw_atom[:4] == b"POL1":
            got = V.strong_pol1(raw_atom, atoms_all)
            if got is not None:
                pols_map[h] = got
    keys = sorted({pk for _, pks in pols_map.values() for pk in pks} | {s.actor_pubkey for s in seals_all.values()})
    assert len(keys) == NK, (len(keys), NK)
    key_ix = {k: i for i, k in enumerate(keys)}
    idx_by_cid = {c[0]: i for i, c in enumerate(kcells)}
    verifier_ix: Dict[bytes, int] = {}
    for _cid, schema, _pay, _org, _birth, slots, _edges, _typed in kcells:
        if schema == V.H_SCHEMA["verdict"] and len(slots) > 2:
            verifier_ix.setdefault(slots[2], len(verifier_ix))
    act_parts = [str(len(acts))]
    for act in acts:
        kind_code = _PIVOT_ACT_CODES.get(str(act["act"]), 4)
        k_idx = key_ix.get(act["key"], NK)
        t_idx = idx_by_cid[act["cell"]]
        v_idx = verifier_ix.get(act["vid"], len(verifier_ix)) if act["act"] == "withdraw" else 0
        act_parts += [str(kind_code), str(k_idx), str(t_idx), str(v_idx)]
    return f"PV {p3_line[3:]} {' '.join(act_parts)}", [c[0] for c in kcells]


def lean_pivot_predict(repo, scope: str, acts: Sequence[Dict[str, object]],
                       at: Optional[str] = None) -> List[Dict[str, object]]:
    """Decode `vars1exec` `"PV"` output for `acts` into `[{refused, flips}]` matching `NextTip.predict`."""
    line, cids = exec_facts_pivot(repo, scope, acts, at=at)
    nums = exec_statuses(line)
    cnt = nums[0]; pos = 1
    assert cnt == len(acts), (cnt, len(acts))
    out: List[Dict[str, object]] = []
    for _ in range(cnt):
        refused = bool(nums[pos]); pos += 1
        nflips = nums[pos]; pos += 1
        flips: Dict[bytes, Dict[str, Tuple[bool, bool]]] = {}
        for _ in range(nflips):
            v, s0, s1, g0, g1 = nums[pos:pos + 5]; pos += 5
            row: Dict[str, Tuple[bool, bool]] = {}
            if s0 != s1:
                row["settled"] = (bool(s0), bool(s1))
            if g0 != g1:
                row["grounded"] = (bool(g0), bool(g1))
            if row:
                flips[cids[v]] = row
        out.append({"refused": True} if refused else {"refused": False, "flips": flips})
    assert pos == len(nums), (pos, len(nums))
    return out


_LAG_FOLLOW_NAMES = {
    0: None,
    1: "drop-acceptance",
    2: "invalidate-source-here",
    3: "accept",
    4: "cross-seal",
    5: "out-of-reach",
}
_LAG_KIND_NAMES = {0: "invalidates", 1: "retires", 2: "supersedes"}


def exec_facts_lag(here, scope_here: str, there, scope_there: str,
                   at: Optional[str] = None) -> Tuple[str, str, str, List[bytes], List[bytes], int, Dict[str, object]]:
    """The Cross-Scope Lag oracle line (`LG ...`) for `vars1exec` (`proofs/Vars1/ExecLag.lean`), built from
    `(here, scope_here)` and `(there, scope_there, at)`."""
    tip_h = here.ref_commit(scope_here)
    tip_t = at or there.ref_commit(scope_there)
    if tip_h is None or tip_t is None:
        raise V.VarsError("lag reads two chains that exist")
    lens_h = here.lens(scope_here)
    lens_t = there.lens(scope_there, at=at)
    ki_h = lens_h["kernel_input"]
    ki_t = lens_t["kernel_input"]
    ko_h = kernel_runner(lens_h["rules"]).run(ki_h)
    ko_t = kernel_runner(lens_t["rules"]).run(ki_t)
    p3_h, _ = exec_facts_pass3(ki_h, ko_h)
    p3_t, _ = exec_facts_pass3(ki_t, ko_t)
    assert p3_h.startswith("P3 ") and p3_t.startswith("P3 ")
    _, _, kcells_h, _, _ = read_kernel_input(ki_h)
    _, _, kcells_t, _, _ = read_kernel_input(ki_t)
    cids_h = [c[0] for c in kcells_h]
    cids_t = [c[0] for c in kcells_t]
    idx_h = {c: i for i, c in enumerate(cids_h)}
    idx_t = {c: i for i, c in enumerate(cids_t)}
    all_cids = sorted(set(cids_h) | set(cids_t))
    uid_of = {c: i for i, c in enumerate(all_cids)}
    uid_in_here = [int(c in idx_h) for c in all_cids]
    cells_h, atoms_h = lens_h["cells"], lens_h["atoms"]
    here_there_origin = [int(_origin(atoms_h, cells_h[c[0]]) == scope_there) for c in kcells_h]
    here_owner_pol = [int(c[1] in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) and len(c[5]) > 0 and c[5][0] == V.H_OWNER) for c in kcells_h]
    here_uid = [uid_of[c] for c in cids_h]
    there_uid = [uid_of[c] for c in cids_t]
    shared_cids = sorted(
        c for c in cids_h
        if _origin(atoms_h, cells_h[c]) == scope_there and c in idx_t and cells_h[c].h_schema != V.H_SCHEMA["scope"]
    )
    shared_pairs = [val for c in shared_cids for val in (idx_h[c], idx_t[c])]
    parts = [
        "LG", p3_h[3:], p3_t[3:],
        str(len(all_cids)), *map(str, uid_in_here),
        *map(str, here_there_origin), *map(str, here_owner_pol),
        *map(str, here_uid), *map(str, there_uid),
        str(len(shared_cids)), *map(str, shared_pairs),
    ]
    return " ".join(parts), tip_h, tip_t, cids_h, all_cids, len(shared_cids), lens_h


def lean_lag(here, scope_here: str, there, scope_there: str,
             at: Optional[str] = None) -> Dict[str, object]:
    """Decode `vars1exec` `"LG"` output into the exact structure returned by `vars1.lag`."""
    line, tip_h, tip_t, cids_h, all_cids, n_shared, lens_h = exec_facts_lag(
        here, scope_here, there, scope_there, at=at,
    )
    nums = exec_statuses(line)
    cells_h, atoms_h = lens_h["cells"], lens_h["atoms"]
    cnt = nums[0]; pos = 1
    rows: List[Dict[str, object]] = []
    for _ in range(cnt):
        h_idx, st_h, st_t, fcode = nums[pos:pos + 4]; pos += 4
        follow = _LAG_FOLLOW_NAMES[fcode]
        edges_b: List[Dict[str, object]] = []
        len_b = nums[pos]; pos += 1
        for _ in range(len_b):
            u_idx, kcode = nums[pos], nums[pos + 1]
            src_here = bool(nums[pos + 2])
            pos += 3
            edges_b.append({
                "source": all_cids[u_idx].hex(),
                "kind": _LAG_KIND_NAMES[kcode],
                "source_here": src_here,
            })
        edges_a: List[Dict[str, object]] = []
        len_a = nums[pos]; pos += 1
        for _ in range(len_a):
            u_idx, kcode = nums[pos], nums[pos + 1]
            sh_a = bool(nums[pos + 2])
            pos += 3
            edges_a.append({
                "source": all_cids[u_idx].hex(),
                "kind": _LAG_KIND_NAMES[kcode],
                "source_here": sh_a,
            })
        len_pins = nums[pos]; pos += 1
        pinned_by = [cids_h[nums[pos + i]].hex() for i in range(len_pins)]; pos += len_pins
        len_rests = nums[pos]; pos += 1
        rests_here = [cids_h[nums[pos + i]].hex() for i in range(len_rests)]; pos += len_rests
        cid = cids_h[h_idx]
        rows.append({
            "cell": cid.hex(),
            "name": V.parse_utf8(atoms_h[cells_h[cid].h_slot_name]),
            "stands_here": bool(st_h),
            "stands_there": bool(st_t),
            "edges_there_only": edges_b,
            "edges_here_only": edges_a,
            "pinned_by": pinned_by,
            "rests_here": rests_here,
            "follow": follow,
        })
    assert pos == len(nums), (pos, len(nums))
    return {
        "here": {"scope": scope_here, "tip": tip_h},
        "there": {"scope": scope_there, "tip": tip_t},
        "shared": n_shared,
        "lag": rows,
    }


def compute_replay_ok(ki: Dict[str, object], lens: Dict[str, object]) -> List[Tuple[int, int]]:
    """Verify `(witness_idx, target_idx)` replay pairs independently of `lens["counted_witnesses"]`."""
    cells, atoms = lens["cells"], lens["atoms"]
    kc = ki["cells"]
    replay_memo: Dict[bytes, str] = {}
    pairs: Set[Tuple[int, int]] = set()
    for vi, c in enumerate(kc):
        if c["schema"] not in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) or c["slots"][1] == V.H_EMPTY:
            continue
        req, exp = c["slots"][1], c["slots"][2]
        for ci, cw in enumerate(kc):
            if cw["schema"] == V.H_SCHEMA["checkpoint"]:
                cc = cells[cw["id"]]
                if cc.slots[0] != req or cc.slots[4] != V.H_NORMAL_FORM:
                    continue
                try:
                    if V.verify_checkpoint_replay(cc, atoms, cells, gate_mode=False, memo=replay_memo) != "REPLAYED":
                        continue
                except V.VarsError:
                    continue
                _, th = V.sgs1_term_hash(atoms[cc.h_payload])
                if th == exp:
                    pairs.add((ci, vi))
            elif cw["schema"] == V.H_SCHEMA["cycle_witness"]:
                if V.cycle_witness_answers(cells[cw["id"]], req, exp, atoms):
                    pairs.add((ci, vi))
    return sorted(pairs)


FOLD_BIN = Path(__file__).resolve().parent / "proofs" / ".lake" / "build" / "bin" / "vars1fold"
_FOLD: Optional[subprocess.Popen] = None


def fold_facts(kernel_input: bytes) -> str:
    """The input line for `vars1fold` (the model's own fold: `proofs/Vars1/Fold.lean` under v1, `Fold2.lean` under
    v2), read only from the kernel's input: policies, cell kinds and policy slots, edges, births, the verified seals
    with their first commit, and under v2 the rules each scope names and every cell's typed references."""
    v2, pols, kcells, seals, C = read_kernel_input(kernel_input)
    pol_ix = {}
    words = lambda off, k=1: struct.unpack_from(f"<{k}I", kernel_input, off)
    off = 4 if v2 else 0
    P = words(off + 12)[0]; off += 16
    for i in range(P):
        pol_ix[kernel_input[off:off + 32]] = i
        off += 40 + 4 * words(off + 36)[0]
    codes = {V.H_SCHEMA["scope"]: 1, V.H_SCHEMA["acceptance"]: 2, V.H_SCHEMA["contract"]: 3,
             V.H_SCHEMA["decision"]: 4, V.H_SCHEMA["question"]: 5, V.H_SCHEMA["verdict"]: 6, V.H_META_SCHEMA: 7}
    rules_ix: Dict[bytes, int] = {V.H_LENS_KERNEL: 0}
    cells, g = [], None
    for i, (cid, schema, _payload, origin, birth, slots, edges, typed) in enumerate(kcells):
        code = codes.get(schema, 0)
        pol = lambda h: 0 if h == V.H_EMPTY or h not in pol_ix else pol_ix[h] + 1
        owner = code in (3, 4) and slots[0] == V.H_OWNER
        custom = pol(slots[3]) if code in (3, 4) else pol(slots[1]) if code == 5 else 0
        p0, p1 = (pol(slots[0]), pol(slots[1])) if code == 1 else (0, 0)
        rules = rules_ix.setdefault(slots[2], len(rules_ix)) if code == 1 else 0
        if code == 1 and origin == 0 and birth == 0:
            g = i
        row = [code, int(origin == 0), int(cid in V.STD_SCHEMA_IDS), birth, int(owner), custom, p0, p1]
        if v2:
            row.append(rules)
        lists = [edges[2], edges[3], edges[4]] + ([typed] if v2 else [])
        cells.append((row, lists))
    parts = [2 if v2 else 1, len(kcells), len(pols), C, len(seals), g]
    for thr, keys in pols:
        parts += [thr, len(keys), *keys]
    for row, lists in cells:
        parts += row
        for lst in lists:
            parts += [len(lst), *lst]
    for t in seals:
        parts += list(t)
    return " ".join(map(str, parts))


def model_fold(line: str) -> List[int]:
    global _FOLD
    if _FOLD is None:
        if not FOLD_BIN.exists():
            raise RuntimeError("build the model fold first: cd proofs && lake build vars1fold")
        _FOLD = subprocess.Popen([str(FOLD_BIN)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    _FOLD.stdin.write(line + "\n")
    _FOLD.stdin.flush()
    out = _FOLD.stdout.readline().strip()
    if out == "E" or not out:
        raise RuntimeError(f"vars1fold rejected the facts line ({out or 'no output'})")
    return [int(x) for x in out.split()]


def lean_checks(kernel_input: bytes, raw: bytes, lens: Optional[Dict[str, object]] = None) -> List[Tuple[str, str]]:
    """I9 and I10 on one kernel input and the rules kernel's output for it, in either encoding.

    I9: the proved executable lens (proofs/Vars1/Exec.lean & ExecPass3.lean, compiled) computes the kernel's own
    status bytes from the kernel's input and fold output, matches `minds_verify` (`pass3_at_tip`, `grounded_at_tip`),
    and when `lens` is given matches `vars1.py`'s `settled`, `provisional`, and `grounded` for every cell.
    I10: the model's own fold (proofs/Vars1/Fold.lean, compiled; under v2 Fold2.lean, with the rotation delay and
    rules-change quarantine of §4.1 latches 4a and 4b) reproduces the kernel's governing scope, Authorized bits and
    edge authorizations from the kernel's input alone."""
    out: List[Tuple[str, str]] = []
    line_p3, kstatus = exec_facts_pass3(kernel_input, raw)
    ep3 = exec_statuses(line_p3)
    estatus = [w & 127 for w in ep3]
    n = len(kstatus)
    mfold = model_fold(fold_facts(kernel_input))
    kfold = [int.from_bytes(raw[:4], "little"), *raw[4 + n:4 + 2 * n], *raw[4 + 2 * n:]]
    if mfold != kfold:
        i = next((i for i, (a, b) in enumerate(zip(mfold, kfold)) if a != b), min(len(mfold), len(kfold)))
        what = "scope" if i == 0 else f"Authorized of cell {i - 1}" if i <= n else f"edge latch {i - 1 - n}"
        out.append(("I10", f"model fold disagrees with the kernel on {what}: "
                           f"model={mfold[i:i+1]} kernel={kfold[i:i+1]}"))
    if list(kstatus) != estatus:
        i = next(i for i, (a, b) in enumerate(zip(kstatus, estatus)) if a != b)
        out.append(("I9", f"Lean exec disagrees with the kernel at cell {i}: kernel={kstatus[i]} exec={estatus[i]}"))
    encoding = V.KNOWN_RULES[lens["rules"]] if lens is not None else (
        "v2" if len(kernel_input) >= 4 and struct.unpack_from("<I", kernel_input, 0)[0] == V.KERNEL2_MAGIC else "v1")
    ki = V.parse_kernel_input(kernel_input, encoding)
    g_low = V.grounded_at_tip(ki, raw, assume_replay=False)
    for i, c in enumerate(ki["cells"]):
        if c["schema"] in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) and c["slots"][1] == V.H_EMPTY:
            want_s = V.pass3_at_tip(ki, raw, i)[0]
            got_s = bool(ep3[i] & 128)
            if got_s != want_s:
                out.append(("I9", f"Lean Pass 3 disagrees with minds_verify pass3_at_tip at cell {i}: "
                                   f"exec={got_s} verify={want_s}"))
                break
        got_g = bool(ep3[i] & 512)
        if got_g != g_low[i]:
            out.append(("I9", f"Lean Grounded disagrees with minds_verify grounded_at_tip at cell {i}: "
                               f"exec={got_g} verify={g_low[i]}"))
            break
    if lens is not None:
        rok = compute_replay_ok(ki, lens)
        ep3_full = exec_statuses(exec_facts_pass3(kernel_input, raw, rok)[0]) if rok else ep3
        for i, c in enumerate(ki["cells"]):
            cid = c["id"]
            for bit, key in ((128, "settled"), (256, "provisional"), (512, "grounded")):
                got_v = bool(ep3_full[i] & bit)
                want_v = bool(lens[key][cid])
                if got_v != want_v:
                    out.append(("I9", f"Lean {key} disagrees with vars1 at cell {i} ({cid.hex()[:10]}): "
                                       f"exec={got_v} lens={want_v}"))
                    return out
    return out


class KernelWords:
    """A kernel input (VARS-1-SPEC.md §4.3; under v2, RULES-V2.md §3) taken apart so that it can be changed and
    written back, in either encoding."""

    OWN_POLICY = tuple(V.H_SCHEMA[name] for name in ("contract", "decision", "question", "acceptance"))
    CHANGES = ("seal", "unseal", "edge", "unedge", "slot", "threshold", "schema")

    def __init__(self, data: bytes) -> None:
        at = 0

        def words(k: int) -> List[int]:
            nonlocal at
            at += 4 * k
            return list(struct.unpack_from(f"<{k}I", data, at - 4 * k))

        def ids(k: int) -> List[bytes]:
            nonlocal at
            at += 32 * k
            return [data[at - 32 * (k - j): at - 32 * (k - j - 1)] for j in range(k)]

        self.v2 = struct.unpack_from("<I", data)[0] == V.KERNEL2_MAGIC
        words(int(self.v2))
        self.commits, n, self.keys, n_pols = words(4)
        self.pols: List[Dict] = []
        for _ in range(n_pols):
            (pid,), (thr, m) = ids(1), words(2)
            self.pols.append({"id": pid, "thr": thr, "keys": words(m)})
        self.cells: List[Dict] = []
        for _ in range(n):
            head, (origin, birth, k) = ids(5), words(3)  # id, schema, payload, name, loss
            c: Dict = {"head": head, "schema": head[1], "origin": origin, "birth": birth, "slots": ids(k)}
            c["mask"] = words(2 if self.v2 else 0)
            c["edges"] = [words(words(1)[0]) for _ in range(5)]
            c["refs"] = words(2 * words(1)[0]) if self.v2 else None
            self.cells.append(c)
        self.seals = [words(4) for _ in range(words(1)[0])]
        assert at == len(data), "the input is not read to its end"

    def write(self) -> bytes:
        w = lambda *x: struct.pack(f"<{len(x)}I", *x)
        out = [w(V.KERNEL2_MAGIC)] if self.v2 else []
        out.append(w(self.commits, len(self.cells), self.keys, len(self.pols)))
        for p in self.pols:
            out += [p["id"], w(p["thr"], len(p["keys"]), *p["keys"])]
        for c in self.cells:
            out += [*c["head"], w(c["origin"], c["birth"], len(c["slots"])), *c["slots"], w(*c["mask"])]
            out += [w(len(e), *e) for e in c["edges"]]
            if self.v2:
                out.append(w(len(c["refs"]) // 2, *c["refs"]))
        return b"".join([*out, w(len(self.seals)), *(w(*s) for s in self.seals)])

    def change(self, rng: random.Random) -> str:
        """One small change, and its name: a seal more or less, an edge more or less, another word in a slot that
        decides who may evict or what a verdict says, another threshold, another schema of a like cell (a contract and
        a decision; an axiom made a question or a custom schema). The input stays of the shapes the host sends (a
        schema cell has no edges, payload or loss, §1.2 rule 4; an edge names an older cell born no later). Whether
        the fold admits it is the kernel's to say."""
        n, op = len(self.cells), rng.choice(self.CHANGES)
        if op == "seal":
            target = rng.randrange(n)
            ctx = rng.choice([i for i, c in enumerate(self.cells) if c["schema"] == V.H_SCHEMA["scope"]])
            first = max(self.cells[target]["birth"], self.cells[ctx]["birth"])
            self.seals.append([target, ctx, rng.randrange(self.keys), rng.randrange(first, self.commits)])
        elif op == "unseal" and self.seals:
            self.seals.pop(rng.randrange(len(self.seals)))
        elif op == "edge":
            w = rng.randrange(1, n)
            v, edges = rng.randrange(w), self.cells[w]["edges"][rng.choice((0, 2, 3, 4))]
            asked = [i for i in range(w) if self.cells[i]["schema"] in self.OWN_POLICY]
            if asked and rng.random() < 0.5:
                v = rng.choice(asked)  # a cell whose own slots say who may evict it
            if (self.cells[w]["schema"] != V.H_META_SCHEMA and v not in edges
                    and self.cells[v]["birth"] <= self.cells[w]["birth"]):
                edges.append(v)
                edges.sort()
        elif op == "unedge":
            lists = [e for c in self.cells for e in c["edges"] if e]
            if lists:
                edges = rng.choice(lists)
                edges.pop(rng.randrange(len(edges)))
        elif op == "slot":
            policy = rng.choice([V.H_EMPTY] + [p["id"] for p in self.pols])
            says = {V.H_SCHEMA["verdict"]: [(1, V.H_ATTESTED), (1, V.H_VERDICT_INVALID)],
                    V.H_SCHEMA["question"]: [(1, policy)]}
            for name in ("contract", "decision"):
                says[V.H_SCHEMA[name]] = [(0, V.H_OWNER), (0, V.H_PROVISIONAL), (3, policy), (3, policy)]
            cells = [c for c in self.cells if c["schema"] in says]
            if cells:
                c = rng.choice(cells)
                slot, word = rng.choice(says[c["schema"]])
                c["slots"][slot] = word
        elif op == "threshold":
            p = rng.choice(self.pols)
            p["thr"] = rng.randint(1, len(set(p["keys"])))
        elif op == "schema":
            S = V.H_SCHEMA
            like = {S["contract"]: S["decision"], S["decision"]: S["contract"],
                    S["axiom"]: rng.choice((S["question"], V.H_META_SCHEMA))}
            cells = [c for c in self.cells if c["schema"] in like and c["origin"] == 0]
            if cells:
                c = rng.choice(cells)
                c["schema"] = c["head"][1] = like[c["schema"]]
                if c["schema"] == S["question"]:
                    c["slots"] = [V.H_EMPTY, V.H_EMPTY]
                elif c["schema"] == V.H_META_SCHEMA:
                    c["head"][2] = c["head"][4] = V.H_EMPTY
                    c["edges"] = [[] for _ in range(5)]
        return op


def small_world(v2: bool) -> KernelWords:
    """A kernel input written by hand, in four commits, that both rules admit: genesis; a peer's scope (cell 1) and
    axiom (3), a local axiom (2) and an acceptance (4) of the peer's; its new version (5), a contract (6) and a custom
    schema (7); a rotation to the same roster (8). Keys 0 and 1 are the roster, 2 of 2; key 2 is the peer's; key 3
    nobody's. The kernel reads verified facts, so no signature is needed."""
    S, word = V.H_SCHEMA, lambda text: V.sha256(b"small world: " + text.encode())
    k = object.__new__(KernelWords)
    k.v2, k.commits, k.keys = v2, 4, 4
    roster, peer = word("roster"), word("peer")
    k.pols = [{"id": roster, "thr": 2, "keys": [0, 1]}, {"id": peer, "thr": 1, "keys": [2]}]
    rules = V.H_LENS_KERNEL_V2 if v2 else V.H_LENS_KERNEL
    k.cells = []

    def cell(schema: bytes, name: str, birth: int, slots: Sequence[bytes] = (), origin: int = 0,
             payload: Optional[bytes] = None, supersedes: Sequence[int] = (), refs: Sequence[int] = ()) -> bytes:
        cid = word(f"cell {len(k.cells)}")
        k.cells.append({"head": [cid, schema, payload or word(f"payload {name}"), word(name),
                                 word("loss") if supersedes else V.H_EMPTY],
                        "schema": schema, "origin": origin, "birth": birth, "slots": list(slots),
                        "mask": [0, 0] if v2 else [], "edges": [[], [], list(supersedes), [], []],
                        "refs": list(refs) if v2 else None})
        return cid
    cell(S["scope"], "SCOPE", 0, (roster, roster, rules))
    theirs = cell(S["scope"], "peer SCOPE", 1, (peer, peer, rules), origin=1)
    cell(S["axiom"], "x", 1)
    fact = cell(S["axiom"], "peer x", 1, origin=1)
    cell(S["acceptance"], "acc", 1, (word("peer name"), theirs), payload=fact, refs=(0, 3, 2, 1))
    cell(S["axiom"], "x", 2, supersedes=(2,))
    cell(S["contract"], "con", 2, (V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, roster))
    cell(V.H_META_SCHEMA, "schema", 2, (word("descriptor"),), payload=V.H_EMPTY)
    cell(S["scope"], "SCOPE", 3, (roster, roster, rules), supersedes=(0,))
    k.seals = [[i, 0, key, c["birth"]] for i, c in enumerate(k.cells) if c["origin"] == 0 for key in (0, 1)]
    k.seals += [[1, 1, 2, 1], [3, 1, 2, 1]]
    return k


def refusals(v2: bool) -> List[Tuple[str, int, bytes]]:
    """Inputs one step from `small_world` and the code each is refused with (kernel/src/lib.rs; VARS-1-SPEC.md §3, §4.1,
    RULES-V2.md §3): what a host or a store may not say, one rule at a time."""
    S, out = V.H_SCHEMA, []
    MALFORMED, BAD_EDGE, REFS, HUGE = -1, -2, -6, 0xFFFFFFFF

    def case(name: str, code: int, change) -> None:
        k = small_world(v2)
        said = change(k)
        out.append((name, code, said if isinstance(said, bytes) else k.write()))

    def put(path: Sequence, value):
        def change(k: KernelWords) -> None:
            at = getattr(k, path[0])
            for step in path[1:-1]:
                at = at[step]
            at[path[-1]] = value
        return change

    def drop_seals(target: int, *keys: int):
        def change(k: KernelWords) -> None:
            k.seals = [s for s in k.seals if s[0] != target or s[2] not in keys]
        return change

    def add(what: str, *rows):
        return lambda k: getattr(k, what).extend(list(r) for r in rows)

    head = 4 if v2 else 0  # the magic word
    word_at = lambda i, value: lambda k: (lambda b: b[:head + 4 * i] + struct.pack("<I", value) + b[head + 4 * i + 4:])(
        k.write())
    case("no commits and no cells", MALFORMED, lambda k: k.write()[:head] + bytes(20))
    case("more cells than bytes", MALFORMED, word_at(1, HUGE))
    case("more keys than bytes", MALFORMED, word_at(2, HUGE))
    case("more policies than bytes", MALFORMED, word_at(3, HUGE))
    case("a byte after the end", MALFORMED, lambda k: k.write() + b"\0")
    case("the last word cut", MALFORMED, lambda k: k.write()[:-4])
    case("more seals than bytes", MALFORMED,
         lambda k: k.write()[:-4 - 16 * len(k.seals)] + struct.pack("<I", HUGE) + k.write()[-16 * len(k.seals):])
    case("an edge list longer than the input", MALFORMED,
         lambda k: (lambda b, at: b[:at] + struct.pack("<I", 1 << 20) + b[at + 4:])(k.write(), k.write().index(
             k.cells[7]["head"][0]) + 160 + 12 + 32 + (8 if v2 else 0)))
    case("a policy key no key table holds", MALFORMED, put(("pols", 1, "keys"), [4]))
    case("a threshold of nought", MALFORMED, put(("pols", 1, "thr"), 0))
    case("a threshold above the keys", MALFORMED, put(("pols", 0, "thr"), 3))
    case("a cell born after the last commit", MALFORMED, put(("cells", 8, "birth"), 4))
    case("sixty-five slots", MALFORMED, put(("cells", 7, "slots"), [V.H_EMPTY] * 65))
    case("a contract of one slot", MALFORMED, put(("cells", 6, "slots"), [V.H_PROVISIONAL]))
    case("two cells of one id", MALFORMED, lambda k: k.cells[7]["head"].__setitem__(0, k.cells[6]["head"][0]))
    case("a seal on no cell", MALFORMED, add("seals", (9, 0, 0, 3)))
    case("a seal under no cell", MALFORMED, add("seals", (5, 9, 0, 3)))
    case("a seal of no key", MALFORMED, add("seals", (5, 0, 4, 3)))
    case("a seal after the last commit", MALFORMED, add("seals", (5, 0, 0, 4)))
    case("a seal before its cell", MALFORMED, add("seals", (5, 0, 0, 1)))
    case("a seal before its scope", MALFORMED, add("seals", (0, 8, 0, 2)))
    case("an edge to the cell itself", BAD_EDGE, put(("cells", 5, "edges", 0), [5]))
    case("an edge to a cell born later", BAD_EDGE, lambda k: (put(("cells", 4, "edges", 0), [3])(k),
                                                             put(("cells", 3, "birth"), 2)(k))[-1])
    if v2:
        case("another encoding's magic", MALFORMED, lambda k: b"VAR3" + k.write()[4:])
        case("more commits than bytes", -7, word_at(0, HUGE))
        case("a mask beyond the slots", REFS, put(("cells", 7, "mask"), [2, 0]))
        case("a mask on a cell that is no schema", REFS, put(("cells", 6, "mask"), [1, 0]))
        case("a standard schema with another mask", REFS, lambda k: k.cells.append(dict(
            k.cells[7], head=[S["acceptance"], *k.cells[7]["head"][1:]], slots=[V.H_EMPTY, V.H_EMPTY], birth=3)))
        case("a reference twice", REFS, put(("cells", 4, "refs"), [0, 3, 0, 3, 2, 1]))
        case("a reference beyond the slots", REFS, put(("cells", 4, "refs"), [0, 3, 2, 1, 3, 1]))
        case("a reference to a cell of another id", REFS, put(("cells", 4, "refs"), [0, 2, 2, 1]))
        case("a reference left out", REFS, put(("cells", 4, "refs"), [0, 3]))
        case("a reference its schema does not type", REFS, lambda k: (
            put(("cells", 6, "head", 2), k.cells[5]["head"][0])(k), put(("cells", 6, "refs"), [0, 5])(k))[-1])
        case("a reference to a newer cell", BAD_EDGE, lambda k: (
            put(("cells", 4, "head", 2), k.cells[5]["head"][0])(k), put(("cells", 4, "refs"), [0, 5, 2, 1])(k))[-1])
        case("a cell of an unknown schema", MALFORMED, put(("cells", 2, "head", 1), b"\1" * 32))
        case("a rotation back to the v1 rules", -25, put(("cells", 8, "slots", 2), V.H_LENS_KERNEL))
    else:
        case("an acceptance of a newer cell", BAD_EDGE,
             lambda k: put(("cells", 4, "head", 2), k.cells[5]["head"][0])(k))
        case("a peer's cell naming a newer one", BAD_EDGE,
             lambda k: put(("cells", 3, "head", 2), k.cells[4]["head"][0])(k))
    case("two scopes in genesis", -10, lambda k: (put(("cells", 2, "birth"), 0)(k),
        put(("cells", 2, "schema"), S["scope"])(k), put(("cells", 2, "head", 1), S["scope"])(k),
        put(("cells", 2, "slots"), list(k.cells[0]["slots"]))(k), add("seals", (2, 2, 0, 0), (2, 2, 1, 0))(k))[-1])
    case("no scope in genesis", -10, lambda k: (put(("cells", 0, "origin"), 2)(k)))
    case("a genesis scope with a loss", -10, put(("cells", 0, "head", 4), S["axiom"]))
    case("a genesis scope one key sealed", -11, drop_seals(0, 1))
    case("a seal under another scope", -12, add("seals", (5, 1, 0, 2)))
    case("a seal of a key outside the roster", -13, add("seals", (5, 0, 3, 2)))
    case("a cross-seal of a key outside the roster", -14, add("seals", (3, 0, 3, 2)))
    case("a local cell nobody sealed", -15, drop_seals(5, 0, 1))
    case("an evaluator policy outside the roster", -16, lambda k: put(("cells", 6, "slots", 3), k.pols[1]["id"])(k))
    case("a peer's cell before its scope is sealed", -17, drop_seals(1, 2))
    case("two rotations in one commit", -18, lambda k: (k.cells.append(dict(k.cells[8], head=[
        V.sha256(b"small world: a second rotation"), *k.cells[8]["head"][1:]])),
        add("seals", (9, 0, 0, 3), (9, 0, 1, 3))(k))[-1])
    case("a rotation that supersedes nothing", -19, put(("cells", 8, "edges", 2), []))
    case("a rotation that retires", -19, put(("cells", 8, "edges", 3), [2]))
    case("a rotation that invalidates", -19, put(("cells", 8, "edges", 4), [2]))
    case("a rotation one key sealed", -20, drop_seals(8, 1))
    case("an acceptance pinned to no scope", -21, lambda k: (put(("cells", 4, "slots", 1), S["axiom"])(k),
                                                          put(("cells", 4, "refs"), [0, 3])(k) if v2 else None)[-1])
    case("a second binding of a name", -22, put(("cells", 5, "edges", 2), []))
    case("a policy the store does not hold", -23, put(("cells", 0, "slots", 0), S["axiom"]))

    def bound_later(k: KernelWords) -> None:
        # x <- y <- z by name; y's edge has one key of two when z is born, and the second in the commit after
        axiom = dict(k.cells[5], edges=[[], [], [2], [], []])
        k.cells[8] = dict(axiom, head=[V.sha256(b"small world: z"), *axiom["head"][1:]], birth=2,
                          edges=[[], [], [5], [], []])
        k.cells[5]["birth"] = 1
        k.cells[2]["birth"] = 0
        k.seals = [s for s in k.seals if s[0] not in (2, 5, 8)]
        k.seals += [[2, 0, 0, 0], [5, 0, 1, 1], [8, 0, 0, 2], [8, 0, 1, 2], [5, 0, 0, 3]]
    case("a binding reached by an edge authorized only later", -22, bound_later)
    return out


def quorum_history_input(seed: int, n_commits: int, rules: bytes) -> Optional[bytes]:
    """The kernel input of the last tip of one random history the gate admitted; None when one key is the quorum of
    its first scope: there an author's word and the roster's are the same, and most of latch 3 decides nothing."""
    g = Gen(random.Random(seed), v2=V.KNOWN_RULES[rules] == "v2")
    with tempfile.TemporaryDirectory() as tmp:
        it = Interp(Path(tmp), rules)
        assert it.exec_commit(g.genesis()), f"seed {seed}: generated genesis rejected"
        first = KernelWords(V.kernel_facts(SCOPE, it.repo.chain_deltas(it.repo.commit_chain(it.tip)))[0])
        roster = next(c["slots"][0] for c in first.cells if c["schema"] == V.H_SCHEMA["scope"])
        if next(p["thr"] for p in first.pols if p["id"] == roster) < 2:
            return None
        for _ in range(n_commits):
            ops = g.next_commit(it)
            if ops:
                it.exec_commit(ops)
        return V.kernel_facts(SCOPE, it.repo.chain_deltas(it.repo.commit_chain(it.tip)))[0]


_RUNNERS: Dict[bytes, "V.KernelRunner"] = {}


# ---------------------------------------------------------------------------
# I12: cycle witnesses against the model's checker
# ---------------------------------------------------------------------------
CYCLE_BIN = Path(__file__).resolve().parent / "proofs" / ".lake" / "build" / "bin" / "vars1cycle"
_TOY_TAG = b"vars1-toy-state"


def toy_term(i: int) -> tuple:
    """State `i` of a toy table as a Sigma state: a thunk whose hash names it (no Book I term has a state cycle, so
    the transition is substituted, as sigma_resume.STEP allows)."""
    return ("thunk", V.sha256(_TOY_TAG + i.to_bytes(4, "big")))


def toy_step(table: List[tuple]):
    """`sigma_resume.STEP`'s contract over a table: ("nf",), ("blocked",) or ("fire", j, c)."""
    index = {toy_term(i): i for i in range(len(table))}

    def step(term, remaining, env, stats, limits):
        i = index.get(term)
        if i is None or table[i][0] == "nf":
            return None
        if table[i][0] == "blocked":
            raise SG.Unresolved()
        _, j, c = table[i]
        if c > remaining:
            raise SG.BudgetExhausted()
        return toy_term(j), c
    return step


def gen_cycle_cases(rng: random.Random, n_tables: int) -> List[tuple]:
    """(table, start, entry, entry_spent, actions, cost, max_atp): true witnesses read off a simulated orbit, their
    neighbours (one field off by one, another entry, a doubled period, the ceiling below the period or the prefix),
    and random ones."""
    cases = []
    for _ in range(n_tables):
        n = rng.randint(1, 6)
        table = []
        for _ in range(n):
            x = rng.random()
            table.append(("nf",) if x < 0.12 else ("blocked",) if x < 0.2 else
                         ("fire", rng.randrange(n), rng.randint(1, 3)))
        start = rng.randrange(n)
        orbit, spent, s = [], [0], start
        for _ in range(3 * n + 2):
            orbit.append(s)
            if table[s][0] != "fire":
                break
            s, c = table[s][1], table[s][2]
            spent.append(spent[-1] + c)
        truths = []
        seen = {}
        for p, st in enumerate(orbit):
            if st in seen:
                a = seen[st]
                period = p - a
                for q in range(a, len(orbit) - period):
                    truths.append((orbit[q], spent[q], period, spent[q + period] - spent[q]))
                break
            seen[st] = p
        for entry, k, acts, cost in truths[:3]:
            ceil = 10_000_000
            cases.append((table, start, entry, k, acts, cost, ceil))
            cases.append((table, start, entry, k, 2 * acts, 2 * cost, ceil))
            for dk, da, dc in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
                if k + dk >= 0 and acts + da >= 0 and cost + dc >= 0:
                    cases.append((table, start, entry, k + dk, acts + da, cost + dc, ceil))
            cases.append((table, start, (entry + 1) % n, k, acts, cost, ceil))
            cases.append((table, start, entry, k, acts, cost, cost - 1))
            cases.append((table, start, entry, k, acts, cost, max(cost, k - 1)))
            cases.append((table, start, entry, k, acts, cost, max(cost, k)))
            # at the gate's own ceiling, an entry exactly at it (replayed, as any other) and one above it: refused by
            # verify_cycle, NOT_ASSESSED by the gate (§5)
            cases.append((table, start, entry, 10_000_000 + 1 + k, acts, cost, 10_000_000))
            cases.append((table, start, entry, 10_000_000 + 1 + k, 0, cost, 10_000_000))
            cases.append((table, start, entry, k, acts, ceil + 1, ceil))
            cases.append((table, start, entry, ceil + 1, acts, cost, ceil))
        for _ in range(3):
            cases.append((table, start, rng.randrange(n + 1), rng.randint(0, 8), rng.randint(0, 4), rng.randint(0, 9),
                          rng.choice([10_000_000, rng.randint(0, 9)])))
    return cases


def model_cycle(cases: List[tuple]) -> List[str]:
    """`vars1cycle`'s answers, one per case: two letters (P, N, R), `checkCycle`'s then `gateCycle`'s."""
    if not CYCLE_BIN.exists():
        raise RuntimeError("build the model's cycle checker first: cd proofs && lake build vars1cycle")
    lines = []
    for table, start, entry, k, acts, cost, ceil in cases:
        enc = []
        for t in table:
            enc += [0] if t[0] == "nf" else [1] if t[0] == "blocked" else [2, t[1], t[2]]
        lines.append(" ".join(map(str, [len(table), *enc, start, entry, k, acts, cost, ceil])))
    out = subprocess.run([str(CYCLE_BIN)], input="\n".join(lines) + "\n", capture_output=True, text=True,
                         check=True).stdout.split()
    if len(out) != len(cases) or any(len(x) != 2 or set(x) - {"P", "N", "R"} for x in out):
        raise RuntimeError(f"vars1cycle answered {out[:5]}… for {len(cases)} cases")
    return out


def python_cycle(case: tuple) -> Tuple[str, Optional[str], Optional[str]]:
    """(verify_cycle, the gate's check, Pass 3) as P/N/R; Pass 3 is P when it counts the witness for a contract of its
    computation expecting H_CYCLE_PROVEN, R when it does not, and "X" when it counts it for another computation or
    another outcome. The vars1 functions run only at their own ceiling (10^7), else None."""
    table, start, entry, k, acts, cost, ceil = case
    env = SR.Environment([], {})
    root_doc, cid = SR.root(toy_term(start)[1], env)
    witness = {"schema": SR.SCHEMA_CYCLE, "computation_id": cid,
               "entry_spent_total": k, "entry_state_id": SR.state_id(SR.encode_state(cid, toy_term(entry))),
               "cycle_action_count": acts, "cycle_cost": cost}
    saved = SR.STEP
    SR.STEP = toy_step(table)
    try:
        v = SR.verify_cycle((root_doc, cid), env, witness, dict(SG.VERIFIER_LIMITS, max_atp=ceil))
        sr = "P" if v == "CYCLE_PROVEN" else "N" if v.startswith("NOT_ASSESSED") else "R"
        if ceil != SG.VERIFIER_LIMITS["max_atp"]:
            return sr, None, None
        atoms: Dict[bytes, bytes] = {}
        env_h = _put(atoms, V.atom_environment([]))
        comp_id = _put(atoms, V.atom_computation_root(toy_term(start)[1], env_h))
        assert comp_id.hex() == cid
        u = lambda x: _put(atoms, V.atom_u64(x))
        cell = V.Cell(h_schema=V.H_SCHEMA["cycle_witness"], h_slot_name=_put(atoms, V.atom_utf8("core/cw")),
                      h_payload=bytes.fromhex(witness["entry_state_id"]), slots=(comp_id, u(k), u(acts), u(cost)))
        try:
            r = V.gate_cycle_witness(cell, atoms)
            gate = "P" if r == "CYCLE_PROVEN" else "N" if r == "NOT_ASSESSED" else "?" + r
        except V.VarsError:
            gate = "R"
        other = V.sha256(b"another computation")
        if V.cycle_witness_answers(cell, other, V.H_CYCLE_PROVEN, atoms) or \
                V.cycle_witness_answers(cell, comp_id, V.H_K, atoms):
            return sr, gate, "X"
        return sr, gate, "P" if V.cycle_witness_answers(cell, comp_id, V.H_CYCLE_PROVEN, atoms) else "R"
    finally:
        SR.STEP = saved


def check_cycles(seed: int, n_tables: int) -> Tuple[List[str], Dict[str, int]]:
    """I12 violations and the count of each model verdict (so a run that only ever refuses is visible)."""
    cases = gen_cycle_cases(random.Random(seed), n_tables)
    # the entry ceiling's boundary at the gate's own ceiling: one action costing the ceiling, entered at exactly the
    # ceiling (proven) and one ATP above it (NOT_ASSESSED at the gate), with the period at and above it too
    edge = [("fire", 0, 10_000_000)]
    cases += [(edge, 0, 0, 10_000_000 + d, 1, 10_000_000 + p, 10_000_000) for d in (0, 1) for p in (0, 1)]
    model = model_cycle(cases)
    out, counts = [], {}
    for case, (m, mg) in zip(cases, model):
        sr, gate, pass3 = python_cycle(case)
        counts[m] = counts.get(m, 0) + 1
        if gate is not None:
            counts["gate " + mg] = counts.get("gate " + mg, 0) + 1
            if (m, mg) == ("R", "N"):
                counts["entry above the ceiling"] = counts.get("entry above the ceiling", 0) + 1
        # verify_cycle is checkCycle; the gate is gateCycle; Pass 3 counts exactly what checkCycle proves
        want = (m, mg, "P" if m == "P" else "R") if gate is not None else (m, None, None)
        if (sr, gate, pass3) != want:
            out.append(f"I12: model {m}/{mg}, verify_cycle {sr}, gate {gate}, Pass 3 {pass3} on {case}")
    return out, counts


def kernel_runner(rules: bytes = V.H_LENS_KERNEL) -> "V.KernelRunner":
    if rules not in _RUNNERS:
        _RUNNERS[rules] = V.KernelRunner(rules)
    return _RUNNERS[rules]


def check_tip(it: Interp, prev_latches: Optional[Dict[str, Set]], rng: random.Random, shuffles: int = 1):
    """Return (violations, latches). violations: list of (invariant_id, detail)."""
    out: List[Tuple[str, str]] = []
    try:
        fold = it.repo._evaluate_commit_chain(SCOPE, it.repo.commit_chain(it.tip))
        lens = it.repo.lens(SCOPE)
    except V.VarsError as e:
        return [("I0", f"lens/fold raised VarsError on an admitted tip: {e}")], prev_latches
    except Exception as e:  # noqa: BLE001
        return [("I0", f"lens/fold crashed: {type(e).__name__}: {e}")], prev_latches
    cells, atoms, active = lens["cells"], lens["atoms"], lens["active"]
    encoding = V.KNOWN_RULES[lens["rules"]]

    # I8: a fresh run of the rules kernel (the module of the tip's rules) reproduces the lens's Passes 1-2
    try:
        for cid, bits in kernel_runner(lens["rules"]).statuses(lens).items():
            bad = [n for n, v in bits.items() if lens[n][cid] != v]
            if bad:
                out.append(("I8", f"kernel disagrees on {bad} of {cid.hex()[:10]}"))
                break
    except V.VarsError as e:
        out.append(("I8", str(e)))

    raw = kernel_runner(lens["rules"]).run(lens["kernel_input"])
    out += lean_checks(lens["kernel_input"], raw, lens)

    # I11: a client's Pass 3 from the kernel input (in its rules' encoding) and output alone equals the lens's Settled
    try:
        ki = V.parse_kernel_input(lens["kernel_input"], encoding)
        if encoding == "v2":
            pos = {kc["id"]: j for j, kc in enumerate(ki["cells"])}
            by_value = dict(ki, cells=[dict(kc, refs=[pos[x] for x in (kc["payload"], *kc["slots"]) if x in pos])
                                       for kc in ki["cells"]])
        for i, kcell in enumerate(ki["cells"]):
            c = cells[kcell["id"]]
            if c.h_schema not in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) or c.slots[1] != V.H_EMPTY:
                continue
            got = V.pass3_at_tip(ki, raw, i)[0]
            if encoding == "v2" and V.pass3_at_tip(by_value, raw, i)[0] != got:
                POWER["v2_reading_decides"] += 1
            if got != lens["settled"][kcell["id"]]:
                out.append(("I11", f"client Pass 3 says {got}, lens Settled {lens['settled'][kcell['id']]} "
                                   f"for {kcell['id'].hex()[:10]}"))
                break
    except V.VarsError as e:
        out.append(("I11", f"client Pass 3 raised: {e}"))

    # I13: who a key can withdraw, and what Settled carries across `relies`. Written from §4.2, over the input's indices.
    try:
        ki = V.parse_kernel_input(lens["kernel_input"], encoding)
        t = V._pass3_tables(ki, raw)
        kc, ends = ki["cells"], t["endorsers"]
        scope_adm = t["scope"]["slots"][0]
        for i, c in enumerate(kc):
            if c["schema"] not in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]) or c["slots"][1] != V.H_EMPTY:
                continue
            p = c["slots"][3] if c["slots"][3] != V.H_EMPTY else scope_adm
            thr, pk = ki["pols"][p][0], set(ki["pols"][p][1])
            on = [w for w, x in enumerate(kc) if t["live"][w] and x["schema"] == V.H_SCHEMA["verdict"] and x["payload"] == c["id"]]
            bad = [b for b in on if kc[b]["slots"][1] == V.H_VERDICT_INVALID]
            good = [w for w in on if i in kc[w]["attests"] and kc[w]["slots"][1] == V.H_ATTESTED and kc[w]["slots"][0] == V.H_EMPTY]
            pairs = {k for w in good for k in ends(w) & pk
                     if not any(kc[b]["slots"][2] == kc[w]["slots"][2] and k in ends(b) for b in bad)}
            by_name = {k for w in good for k in ends(w) & pk  # the reading this replaced: any policy key blocks the id
                       if not any(kc[b]["slots"][2] == kc[w]["slots"][2] and ends(b) & pk for b in bad)}
            want = t["live"][i] and len(pairs) >= thr
            if want != lens["settled"][c["id"]]:
                out.append(("I13", f"a key's withdrawal: the spec says {want}, lens Settled {lens['settled'][c['id']]} "
                                   f"for {c['id'].hex()[:10]}"))
                break
            if want != (t["live"][i] and len(by_name) >= thr):
                POWER["withdrawal_decides"] += 1
        order = list(lens["kernel_order"])
        hvec = lambda h: [] if h == V.H_EMPTY else V.parse_hvec(atoms[h], require_sorted=True)
        grounded = {cid: False for cid in order}
        for _ in range(len(order) + 2):  # simultaneous rounds from below, as `grounded_iter` has them
            grounded_next = {}
            for cid in order:
                ok = lens["settled"][cid] and all(grounded.get(g, False) for g in hvec(cells[cid].h_relies))
                if ok and cid in lens["counted_witnesses"]:
                    keys = {k for w, ks in lens["counted_witnesses"][cid].items() if grounded[w] for k in ks}
                    ok = len(keys) >= lens["evaluators"][cid][0]
                grounded_next[cid] = bool(ok)
            if any(grounded[c] and not grounded_next[c] for c in order):
                out.append(("I13", "a round of Grounded removed a cell"))
            grounded = grounded_next
        if grounded != lens["grounded"]:
            out.append(("I13", "Grounded is not the least fixed point of its equation"))
        for cid in order:
            if lens["grounded"][cid] and not lens["settled"][cid]:
                out.append(("I13", f"Grounded and not Settled: {cid.hex()[:10]}"))
            if lens["settled"][cid] and not lens["grounded"][cid] and cells[cid].h_schema in (
                    V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]):
                POWER["settled_not_grounded"] += 1
        low, high = V.grounded_at_tip(ki, raw), V.grounded_at_tip(ki, raw, assume_replay=True)
        for i, c in enumerate(kc):  # a client's bounds hold the lens's answer
            if low[i] and not lens["grounded"][c["id"]] or lens["grounded"][c["id"]] and not high[i]:
                out.append(("I13", f"client bounds {low[i]}, {high[i]}, lens Grounded {lens['grounded'][c['id']]}"
                                   f" for {c['id'].hex()[:10]}"))
                break
    except V.VarsError as e:
        out.append(("I13", f"raised: {e}"))

    # I14: every two tips of a sequence read as one history, from their kernel inputs alone
    try:
        read = V.parse_kernel_input(lens["kernel_input"], encoding)
        for earlier in it.__dict__.setdefault("tips_read", []):
            got = V.compare_histories(earlier, read)
            want = "same" if earlier["commits"] == read["commits"] else "extends"
            if got != (want, None):
                out.append(("I14", f"two tips of one sequence read as {got}, at {earlier['commits']} and {read['commits']} commits"))
        it.tips_read.append(read)
    except V.VarsError as e:
        out.append(("I14", f"raised: {e}"))

    # I15: ExecFrame.lean (`vars1exec` FR/DL) agrees with frame.py:frame and delta.py:dirty across tips
    try:
        out += lean_frame_delta_checks(it.repo, SCOPE, it.tip, it.__dict__.setdefault("frame_tips", []))
    except (V.VarsError, RuntimeError) as e:
        out.append(("I15", f"raised: {e}"))

    # I16: ExecCut.lean (`vars1exec` CT) matches GitVarsRepo.power["grounded"] on eligible cells (roster <= 6)
    try:
        s_cell = cells[lens["scope"]]
        pkeys = lambda h: set(V.parse_hvec(atoms[V.parse_pol1(atoms[h])[1]], require_sorted=True))
        if len(pkeys(s_cell.slots[0]) | pkeys(s_cell.slots[1])) <= 6:
            quorate = (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"])
            hvec = lambda h: [] if h == V.H_EMPTY else V.parse_hvec(atoms[h], require_sorted=True)
            for cid_t, ct in cells.items():
                if (_origin(atoms, ct) != SCOPE or ct.h_schema not in quorate or ct.slots[1] != V.H_EMPTY):
                    continue
                fr, todo = set(), [cid_t]
                while todo:
                    x = todo.pop()
                    if x in cells and x not in fr:
                        fr.add(x)
                        todo += hvec(cells[x].h_relies) + list(lens["counted_witnesses"].get(x, {}))
                if any(cells[x].h_schema not in quorate or cells[x].slots[1] != V.H_EMPTY
                       for x in fr if x in lens["evaluators"]):
                    continue
                py_pw = it.repo.power(SCOPE, cid_t, at=it.tip)
                ln_pw = lean_cut_power(it.repo, SCOPE, cid_t, at=it.tip)
                want_lose = sorted(sorted(k for k in co) for co in py_pw["grounded"]["lose"])
                want_gain = sorted(sorted(k for k in co) for co in py_pw["grounded"]["gain"])
                if (ln_pw["grounded"] != py_pw["status"]["grounded"]
                        or ln_pw["lose"] != want_lose or ln_pw["gain"] != want_gain):
                    out.append(("I16", f"CT mismatch for {cid_t.hex()[:10]}: "
                                       f"lean={ln_pw} py={(py_pw['status']['grounded'], want_lose, want_gain)}"))
                    break
    except (V.VarsError, RuntimeError) as e:
        out.append(("I16", f"raised: {e}"))

    # I17: ExecPivot.lean (`vars1exec` PV) matches NextTip.predict on all non-seal menu acts
    try:
        mc = _minds_chain()
        prev_scope = mc.SCOPE
        mc.SCOPE = SCOPE
        try:
            nt = object.__new__(mc.NextTip)
            nt.repo_dir, nt.repo, nt.tip = it.path, it.repo, it.tip
            nt.lens, nt.cells, nt.atoms, nt.names = lens, cells, atoms, {}
            nt.scope = lens["scope"]
            nt.adm = nt.pol(cells[nt.scope].slots[0])
            nt.keys = sorted(nt.adm[1])
            nt.latched = fold["latched_edge_auth"]
            pv_acts = [a for a in nt.menu(every=False) if a["act"] != "seal"]
            outsider = next((pk for pk in PKS if pk not in nt.adm[1]), None)
            judged_local = next(
                (d for d in lens["evaluators"]
                 if nt.name(d).startswith(f"{SCOPE}/") and nt.judged(d)),
                None,
            )
            if outsider is not None and judged_local is not None:
                pv_acts.append({"act": "attest", "key": outsider, "cell": judged_local})
            if pv_acts:
                ln_preds = lean_pivot_predict(it.repo, SCOPE, pv_acts, at=it.tip)
                for a, ln_p in zip(pv_acts, ln_preds):
                    py_p = nt.predict(a)
                    if ln_p != py_p:
                        out.append(("I17", f"PV mismatch on {a['act']} cell={a['cell'].hex()[:10]}: "
                                           f"lean={ln_p} py={py_p}"))
                        break
        finally:
            mc.SCOPE = prev_scope
    except (V.VarsError, RuntimeError) as e:
        out.append(("I17", f"raised: {e}"))

    # I1
    by_name: Dict[bytes, List[bytes]] = {}
    for cid, c in cells.items():
        if cid not in V.STD_SCHEMA_IDS and _origin(atoms, c) == SCOPE and active[cid]:
            by_name.setdefault(c.h_slot_name, []).append(cid)
    for nm, cids in by_name.items():
        if len(cids) > 1:
            out.append(("I1", f"{len(cids)} Active bindings of {V.parse_utf8(atoms[nm])!r}: {[x.hex()[:10] for x in cids]}"))

    # I2
    st = oracle_stale(atoms, cells, active, set(fold["latched_acc_auth"]),
                      fold["value_refs"] if encoding == "v2" else None)
    diff = sorted(cid.hex()[:10] + ("+" if st[cid] else "-") for cid in cells if st[cid] != lens["stale"][cid])
    if diff:
        out.append(("I2", f"Stale differs from the LFP oracle (+ oracle Stale, - oracle fresh): {diff}"))

    # I3 / I3b
    oe = oracle_edges(it)
    le = set(fold["latched_edge_auth"])
    oe_f = oracle_edges(it, foreign_initial=True) if oe != le else oe
    known_tag = " [explained by foreign InitialEndorsers]"
    for cid in cells:
        if active[cid]:
            for vid in _items(atoms, cells[cid].h_supersedes):
                if (cid, vid, "supersedes") not in oe:
                    tag = known_tag if (cid, vid, "supersedes") in oe_f and oe_f == le else ""
                    out.append(("I3", f"Active {cid.hex()[:10]} supersedes {vid.hex()[:10]} without spec authorization{tag}"))
    if oe != le:
        fmt = lambda s: sorted(f"{w.hex()[:8]}-{k[:3]}->{v.hex()[:8]}" for w, v, k in s)  # noqa: E731
        tag = known_tag if oe_f == le else ""
        out.append(("I3b", f"latched edges != spec oracle; impl-only {fmt(le - oe)} oracle-only {fmt(oe - le)}{tag}"))

    # I3c: acceptance, custom-schema and scope latches equal the spec oracle
    oa = oracle_auth(it)
    for k, fk in (("acc", "latched_acc_auth"), ("schema", "latched_schema_auth"), ("scope", "latched_scope_auth")):
        got = set(fold[fk])
        if got != oa[k]:
            fmt = lambda xs: sorted(x.hex()[:10] for x in xs)  # noqa: E731
            out.append(("I3c", f"{k} latches != spec oracle; impl-only {fmt(got - oa[k])} oracle-only {fmt(oa[k] - got)}"))

    # I4
    for cid, c in cells.items():
        if not lens["settled"].get(cid) or c.h_schema not in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"]):
            continue
        req, exp = c.slots[1], c.slots[2]
        if req == V.H_EMPTY:
            continue
        ok = False
        for wid, w in cells.items():
            if (w.h_schema == V.H_SCHEMA["verdict"] and w.h_payload == cid and cid in _items(atoms, w.h_attests)
                    and w.slots[1] == V.H_REPLAYED and active[wid] and not lens["stale"][wid] and w.slots[0] in cells):
                ck = cells[w.slots[0]]
                if not (ck.slots[0] == req and active[w.slots[0]] and not lens["stale"][w.slots[0]]):
                    continue
                if ck.h_schema == V.H_SCHEMA["checkpoint"] and full_replay_term_hash(ck, atoms) == exp:
                    ok = True
                if ck.h_schema == V.H_SCHEMA["cycle_witness"] and exp == V.H_CYCLE_PROVEN and oracle_cycle(ck, atoms):
                    ok = True
        if not ok:
            out.append(("I4", f"Settled {cid.hex()[:10]} has no REPLAYED witness: neither a full replay with term_hash == "
                              f"expected nor a cycle witness verify_cycle proves for H_CYCLE_PROVEN"))

    # I7: the scope the fold governs with is the one Active local scope cell
    act_scopes = [cid for cid, c in cells.items() if c.h_schema == V.H_SCHEMA["scope"] and _origin(atoms, c) == SCOPE and active[cid]]
    if act_scopes != [fold["active_scope_id"]]:
        out.append(("I7", f"fold governs with {fold['active_scope_id'].hex()[:10]} but Active local scopes are "
                          f"{[x.hex()[:10] for x in act_scopes]}"))
    # I7b: the interpreter's own governing scope (it keeps latch 4a from the spec's words; the generator seals under it
    # and the oracles' history records it) is the fold's. Without this a model that kept a stale scope would only see
    # its later proposals refused, which the run discards (Codex review of PR #23, P23-F1)
    if it.cur is not None and it.ids[it.cur] != fold["active_scope_id"]:
        out.append(("I7b", f"the interpreter governs with {it.ids[it.cur].hex()[:10]}, "
                           f"the fold with {fold['active_scope_id'].hex()[:10]}"))

    # I5
    latches = fold_latches(fold)
    if prev_latches is not None:
        for k, prev in prev_latches.items():
            lost = prev - latches[k]
            if lost:
                out.append(("I5", f"{len(lost)} {k} latch(es) unlatched"))

    # I6 (in-process dict order)
    base = lens_digest(lens)
    for _ in range(shuffles):
        srepo = MemoRepo(it.path, shuffle_rng=random.Random(rng.random()), shared=it.repo._tree_memo)
        try:
            other = lens_digest(srepo.lens(SCOPE))
        except Exception as e:  # noqa: BLE001
            out.append(("I6", f"lens under shuffled dict order raised {type(e).__name__}: {e}"))
            break
        if other != base:
            d = {k: (sorted(set(base[k]) ^ set(other[k]))) for k in STATUS_KEYS if base[k] != other[k]}
            out.append(("I6", f"lens depends on dict order: {d}"))
            break
    return out, latches


# ---------------------------------------------------------------------------
# Runner + shrinker
# ---------------------------------------------------------------------------
def run_program(program: List[List[dict]], seed: int = 0, shuffles: int = 1, stop_at_first: bool = True,
                rules: bytes = V.H_LENS_KERNEL):
    """Execute `program` under `rules`; check invariants on each admitted tip. Returns (violations, interp, tmpdir)."""
    tmp = tempfile.TemporaryDirectory()
    it = Interp(Path(tmp.name), rules)
    rng = random.Random(seed ^ 0x5EED)
    prev = None
    viols: List[Tuple[int, str, str]] = []
    for i, ops in enumerate(program):
        admitted = it.exec_commit(ops)
        viols += [(i, "I0", c) for c in it.crashes]
        it.crashes.clear()
        if not admitted:
            continue
        vs, prev = check_tip(it, prev, rng, shuffles)
        viols += [(i, a, b) for a, b in vs]
        if viols and stop_at_first:
            break
    return viols, it, tmp


def generate(seed: int, n_commits: int, shuffles: int = 1, rules: bytes = V.H_LENS_KERNEL):
    """Generate a program under `rules`, interleaved with execution; stop at the first violation."""
    rng = random.Random(seed)
    g = Gen(rng, v2=V.KNOWN_RULES[rules] == "v2")
    tmp = tempfile.TemporaryDirectory()
    it = Interp(Path(tmp.name), rules)
    program: List[List[dict]] = []
    ops = g.genesis()
    if not it.exec_commit(ops):
        tmp.cleanup()
        raise AssertionError(f"seed {seed}: generated genesis rejected: {ops}")
    program.append(ops)
    prev = None
    crng = random.Random(seed ^ 0x5EED)
    vs, prev = check_tip(it, prev, crng, shuffles)
    if vs:
        return program, vs, it, tmp
    soft: List[Tuple[str, str]] = []
    for _ in range(n_commits):
        ops = g.next_commit(it)
        if not ops:
            continue
        admitted = it.exec_commit(ops)
        if it.crashes:  # keep exploring past a gate crash; the failing commit joins the program for shrinking
            if not soft:
                program.append(ops)
                return_soft_at = len(program)
            soft += [("I0", c) for c in it.crashes]
            it.crashes.clear()
        if not admitted:
            continue
        program.append(ops)
        vs, prev = check_tip(it, prev, crng, shuffles)
        if vs:
            return program, soft + vs, it, tmp
    if soft:  # shrink the gate crash on the prefix that produced it
        return program[:return_soft_at], soft, it, tmp
    return program, [], it, tmp


def _fails_with(program, inv: str) -> bool:
    viols, _, tmp = run_program(program, shuffles=3 if inv == "I6" else 0)
    tmp.cleanup()
    return any(v[1] == inv for v in viols)


def shrink(program: List[List[dict]], inv: str, budget: int = 400) -> List[List[dict]]:
    """Greedy delta-debugging: drop commits, ops, then list elements (signers, edges), keeping `inv` failing."""
    best = copy.deepcopy(program)
    tries = 0

    def attempt(cand) -> bool:
        nonlocal best, tries
        tries += 1
        if tries > budget:
            return False
        if _fails_with(cand, inv):
            best = cand
            return True
        return False

    progress = True
    while progress and tries <= budget:
        progress = False
        for i in range(len(best) - 1, 0, -1):  # keep genesis
            if i < len(best) and attempt(best[:i] + best[i + 1:]):
                progress = True
        for i in range(len(best) - 1, -1, -1):
            for j in range(len(best[i]) - 1, -1, -1):
                if i < len(best) and j < len(best[i]) and len(best[i]) > 1:
                    cand = copy.deepcopy(best)
                    del cand[i][j]
                    if attempt(cand):
                        progress = True
        for i in range(len(best)):
            for j in range(len(best[i])):
                op = best[i][j]
                lists = [("signers", None)] + [("edges", k) for k in op.get("edges", {})]
                for field, sub in lists:
                    seq = op.get(field, []) if sub is None else op["edges"].get(sub, [])
                    for x in range(len(seq) - 1, -1, -1):
                        cand = copy.deepcopy(best)
                        tgt = cand[i][j][field] if sub is None else cand[i][j]["edges"][sub]
                        del tgt[x]
                        if attempt(cand):
                            progress = True
                            op = best[i][j]
    return best


def hashseed_digests(repo_dir: Path, seeds=(0, 1, 2)) -> List[str]:
    outs = []
    for s in seeds:
        res = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--lens-digest", str(repo_dir)],
            env={**os.environ, "PYTHONHASHSEED": str(s)}, capture_output=True, text=True, check=False,
        )
        outs.append(res.stdout.strip() if res.returncode == 0 else f"ERR {res.stderr.strip()[-300:]}")
    return outs


# ---------------------------------------------------------------------------
# Shrunk regression programs found by the generator (each FAILS on vars1.py @ f69313a; see report)
# ---------------------------------------------------------------------------
REGRESSIONS: Dict[str, Tuple[str, List[List[dict]]]] = {
    # I7: A foreign schema.scope cell may list the local governing scope in H_supersedes (the gate's rule only asks that a scope be superseded by *a* scope). One local cross-seal plus an ACCEPTANCE of that foreign scope latches the edge, so Pass 1 marks the governing scope Superseded while the fold keeps governing with it: the lens shows no Active local scope.
    'i7_foreign_scope_supersedes_governing_scope': ('I7',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [0], 'adm_thr': 1, 'acc': [0], 'acc_thr': 1, 'signers': [0]}],
         [{'op': 'fscope',
           'h': 'h2',
           'peer': 'peerB',
           'keys': [3],
           'thr': 1,
           'signers': [3],
           'edges': {'supersedes': ['h1']}},
          {'op': 'seal', 'target': 'h2', 'key': 0, 'ctx': None},
          {'op': 'cell',
           'h': 'h3',
           'origin': 'core',
           'kind': 'acceptance',
           'name': 'core/acceptance.0',
           'target': 'h2',
           'peer': 'peerB',
           'fscope': 'h2',
           'edges': {},
           'signers': [0]}]]),
    # I3: A key in both the local roster (2-of-2) and peerB's scope signs a peerB cell, then alone signs a local cell superseding it. vars1.py stores foreign birth endorsers as InitialEndorsers, so AuthorCanEvict latches the edge; spec §4.1 defines InitialEndorsers for local cells only, so the 2-of-2 policy should be needed.
    'i3_foreign_birth_signer_gets_local_author_eviction': ('I3',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [1, 2], 'adm_thr': 2, 'acc': [2], 'acc_thr': 1, 'signers': [1, 2]}],
         [{'op': 'fscope', 'h': 'h2', 'peer': 'peerB', 'keys': [2, 3], 'thr': 1, 'signers': [3]},
          {'op': 'cell',
           'h': 'h3',
           'origin': 'peerB',
           'kind': 'axiom',
           'name': 'peerB/axiom.h3',
           'ctx': 'h2',
           'edges': {},
           'signers': [2]}],
         [{'op': 'cell',
           'h': 'h5',
           'origin': 'core',
           'kind': 'axiom',
           'name': 'core/axiom.0',
           'edges': {'supersedes': ['h3']},
           'signers': [2]}]]),
    # I0: Slot types are not checked. A foreign contract whose evaluator_policy slot is an intrinsic hash (H_K) is admitted; once ACCEPTED, every lens() call at that tip raises KeyError in Pass 3.
    'i0_foreign_contract_untyped_policy_breaks_lens': ('I0',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [0], 'adm_thr': 1, 'acc': [0], 'acc_thr': 1, 'signers': [0]}],
         [{'op': 'fscope', 'h': 'h2', 'peer': 'peerB', 'keys': [3], 'thr': 1, 'signers': [3]},
          {'op': 'cell',
           'h': 'h3',
           'origin': 'peerB',
           'kind': 'contract',
           'name': 'peerB/contract.h3',
           'ctx': 'h2',
           'tier': 'provisional',
           'req': None,
           'exp': 'EMPTY',
           'pol': None,
           'edges': {},
           'signers': [],
           'bad': {'slot': 3, 'val': 'K'}},
          {'op': 'cell',
           'h': 'h4',
           'origin': 'core',
           'kind': 'acceptance',
           'name': 'core/acceptance.0',
           'target': 'h3',
           'peer': 'peerB',
           'fscope': 'h2',
           'edges': {},
           'signers': [0]}]]),
    # I0: As above with a UTF8 atom in evaluator_policy: admitted, then lens() raises VarsError('invalid POL1 atom') at every call on that tip.
    'i0_foreign_contract_non_pol1_policy_breaks_lens': ('I0',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [0], 'adm_thr': 1, 'acc': [0], 'acc_thr': 1, 'signers': [0]}],
         [{'op': 'fscope', 'h': 'h2', 'peer': 'peerB', 'keys': [3], 'thr': 1, 'signers': [3]},
          {'op': 'cell',
           'h': 'h3',
           'origin': 'peerB',
           'kind': 'contract',
           'name': 'peerB/contract.h3',
           'ctx': 'h2',
           'tier': 'provisional',
           'req': None,
           'exp': 'EMPTY',
           'pol': None,
           'edges': {},
           'signers': [],
           'bad': {'slot': 3, 'val': 'utf8'}},
          {'op': 'cell',
           'h': 'h4',
           'origin': 'core',
           'kind': 'acceptance',
           'name': 'core/acceptance.0',
           'target': 'h3',
           'peer': 'peerB',
           'fscope': 'h2',
           'edges': {},
           'signers': [0]}]]),
    # I0: A local contract with an intrinsic hash in evaluator_policy makes the gate raise KeyError instead of VarsError.
    'i0_local_contract_untyped_policy_keyerror_at_gate': ('I0',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [0], 'adm_thr': 1, 'acc': [0], 'acc_thr': 1, 'signers': [0]}],
         [{'op': 'cell',
           'h': 'h2',
           'origin': 'core',
           'kind': 'contract',
           'name': 'core/contract.x',
           'tier': 'provisional',
           'req': None,
           'exp': 'EMPTY',
           'pol': None,
           'edges': {},
           'signers': [0],
           'bad': {'slot': 3, 'val': 'K'}}]]),
    # I0: A checkpoint whose computation_id is a UTF8 atom (and whose SGS1 state carries the same id) makes the gate raise json.JSONDecodeError instead of VarsError; it fires in Check #4, before any seal is checked, so an unsigned commit triggers it.
    'i0_checkpoint_non_root_computation_id_jsondecodeerror_at_gate': ('I0',
        [[{'op': 'genesis', 'h': 'h1', 'adm': [0], 'adm_thr': 1, 'acc': [0], 'acc_thr': 1, 'signers': [0]}],
         [{'op': 'cell',
           'h': 'h2',
           'origin': 'core',
           'kind': 'checkpoint',
           'name': 'core/checkpoint.x',
           'variant': 'h_nf',
           'edges': {},
           'signers': [],
           'bad': {'slot': 0, 'val': 'utf8'}}]]),
}

# Violation classes already frozen as regressions above: (invariant, regex on the detail). The random test fails
# Only on violations matching none of these, so a new class is never hidden behind a known one.
KNOWN_SIGNATURES: List[Tuple[str, str]] = []  # every frozen class is fixed; any hit is a new violation


def is_known(inv: str, detail: str) -> bool:
    return any(inv == k and re.search(rx, detail) for k, rx in KNOWN_SIGNATURES)


class Stranger:
    """What keys no local scope names can add to a commit: scopes of their own under a peer's name or a new one, their seals
    on cells of that origin, and cells whose edges, payloads and slots name anything the store or this commit holds."""

    KINDS = ["axiom", "axiom", "verdict", "verdict", "verdict", "contract", "question", "acceptance", "schema", "checkpoint",
             "computation"]

    def __init__(self, rng: random.Random):
        self.r, self.n, self.keys = rng, 0, STRANGERS

    def h(self) -> str:
        self.n += 1
        return f"z{self.n}"

    def ops(self, it: Interp, fresh: List[str]) -> List[dict]:
        """`fresh`: the handles of the honest cells of this very commit."""
        r, scopes = self.r, [h for h, m in it.meta.items() if m["kind"] == "scope"]
        mine = [h for h in scopes if h[0] == "z"]
        if not mine or r.random() < 0.2:
            keys = r.choice([self.keys[:1], self.keys])
            op = {"op": "fscope", "h": self.h(), "peer": r.choice([*PEERS, "zed"]), "keys": keys, "thr": 1, "signers": keys}
            if r.random() < 0.15:
                op["edges"] = {"supersedes": [r.choice(scopes)]}
            return [op]
        return [self.one(it, r.choice(mine), scopes, list(it.meta) + fresh) for _ in range(r.choice([1, 2, 3]))]

    def one(self, it: Interp, fs: str, scopes: List[str], everything: List[str]) -> dict:
        r, origin, keys = self.r, it.meta[fs]["origin"], it.meta[fs]["adm"]
        of = lambda *kinds: [h for h, m in it.meta.items() if m["kind"] in kinds]  # noqa: E731
        if r.random() < 0.25:
            return {"op": "seal", "target": r.choice([h for h, m in it.meta.items() if m["origin"] == origin]),
                    "key": r.choice(keys), "ctx": fs}
        kind, h = r.choice(self.KINDS), self.h()
        op = {"op": "cell", "h": h, "origin": origin, "kind": kind, "name": f"{origin}/{kind}.{h}", "ctx": fs,
              "signers": [r.choice(keys)]}
        same = [m["name"] for m in it.meta.values() if m["origin"] == origin and m["kind"] == kind]
        if same and r.random() < 0.3:
            op["name"] = r.choice(same)
        judged, edges = of("contract", "question"), {}
        for edge, p, pool in (("relies", 0.3, everything), ("attests", 0.5, judged), ("supersedes", 0.3, of(kind)),
                              ("retires", 0.3, everything), ("invalidates", 0.4, everything)):
            if pool and r.random() < p:
                edges[edge] = r.sample(pool, min(len(pool), r.choice([1, 1, 2])))
        if kind == "verdict":
            op.update(target=r.choice(of("contract") or everything), code=r.choice(["ATTESTED", "INVALID"]),
                      vid=r.choice(["sr", "other"]))
            edges["attests"] = [op["target"]]
            ckpts = of("checkpoint", "cycle_witness")
            if ckpts and r.random() < 0.6:
                op.update(ckpt=r.choice(ckpts), code=r.choice(["REPLAYED", "INVALID"]))
                edges["relies"] = [op["ckpt"]]
        elif kind in ("contract", "question"):
            op.update(pol=r.choice([None, [1, self.keys[:1]], [1, [0]]]), tier=r.choice(["provisional", "owner"]), req=None,
                      exp=r.choice(["EMPTY", "K", f"cell:{r.choice(everything)}"]))
        elif kind == "acceptance":
            op.update(target=r.choice(everything), fscope=r.choice(scopes), peer=origin)
        elif kind == "checkpoint":
            op["variant"] = r.choice(list(CKPT_VARIANTS))
        elif kind == "computation":
            op["comp"] = r.choice(["honest", "fake"])
        op["edges"] = {} if kind == "schema" else edges
        return op


def readings(it: Interp, handles: Sequence[str]) -> Dict[str, object]:
    """What a reader is told of the cells `handles` names: every status, the governing scope, every power table."""
    lens = it.repo.lens(SCOPE)
    out: Dict[str, object] = {k: sorted(h for h in handles if lens[k].get(it.ids[h])) for k in (*STATUS_KEYS, "grounded")}
    out["scope"] = it.cur
    for h in handles:
        m = it.meta[h]
        if m["origin"] == SCOPE and m["kind"] == "contract" and not m.get("req"):
            out[f"power {h}"] = {k: v for k, v in it.repo.power(SCOPE, it.ids[h]).items() if k != "tip"}
    return out


class TestVars1Properties(unittest.TestCase):
    N_SEQS = int(os.environ.get("VARS1_PBT_SEQS", "36"))
    N_COMMITS = int(os.environ.get("VARS1_PBT_COMMITS", "10"))
    SEED0 = int(os.environ.get("VARS1_PBT_SEED", "1"))

    N_SEQS_V2 = int(os.environ.get("VARS1_PBT_SEQS_V2", "16"))
    N_COMMITS_V2 = int(os.environ.get("VARS1_PBT_COMMITS_V2", "24"))  # long enough for a rotation's 16-commit wait

    N_WALKS = int(os.environ.get("VARS1_PBT_WALKS", "6"))
    N_STEPS = int(os.environ.get("VARS1_PBT_STEPS", "900"))

    def test_random_admission_sequences(self) -> None:
        """I0..I11 on every admitted tip of N seeded random sequences (+ PYTHONHASHSEED check on a sample)."""
        self._explore(V.H_LENS_KERNEL, self.N_SEQS, self.N_COMMITS)

    def test_random_admission_sequences_under_v2(self) -> None:
        """I0..I11 on every admitted tip of sequences whose genesis names H_LENS_KERNEL_V2 (I9 on the input's typed
        references, I10 with the model's v2 fold): the gate and twin, the v2 kernel, the Stale oracle reading typed references, the edge
        oracle with the rotation delay of §4.1 latch 4a kept by the interpreter from the spec, and the offline client
        reading the v2 input's reference list. The generator also writes a peer contract naming a foreign verdict in
        its `hash` slot under a second peer scope, and removed keys' consent seals; I7b holds the interpreter's
        governing scope to the fold's at every tip, so its model of the wait cannot drift unseen. The run must reach
        a tip where reading the input's payloads and slots by value, as v1 does, changes Pass 3 (else I11 could not
        tell the readings apart), and rotation waits ended both by consent and by the 16 commits."""
        before = dict(POWER)
        self._explore(V.H_LENS_KERNEL_V2, self.N_SEQS_V2, self.N_COMMITS_V2)
        reached = {k: POWER[k] - before[k] for k in POWER}
        self.assertTrue(all(reached.values()), f"the exploration did not reach every case it is for: {reached}")

    def test_kernel_builds_agree_with_the_model_on_changed_inputs(self) -> None:
        """I9 and I10 on kernel inputs no generated history reaches: from the last tip of a few random histories (whose
        first scope asks two keys or more), a walk of small changes (`KernelWords.change`), each kept when the pinned kernel's fold admits it. The gate and
        the twin take no part, so a step costs milliseconds, and states the generator of histories seldom or never
        writes are common here (a foreign cell nobody accepted whose eviction the roster signed, an evaluator policy
        on a question). The kernel is the pinned one or, with MINDS_KERNEL_WASM or MINDS_KERNEL2_WASM, a mutant built
        by tools/run_mutants.py, of whose rules alone the walk is then made. On an input the pinned kernel refuses the
        build gives the same code."""
        builds = {V.H_LENS_KERNEL: os.environ.get("MINDS_KERNEL_WASM"),
                  V.H_LENS_KERNEL_V2: os.environ.get("MINDS_KERNEL2_WASM")}
        for rules, module in builds.items():
            if any(builds.values()) and not module:
                continue
            real, build = kernel_runner(rules), V.KernelRunner(rules, Path(module) if module else None)
            self.addCleanup(build.close)
            kept: Set[str] = set()
            bits, refused = 0, set()
            starts = ((seed, ki) for seed in range(1000) if (ki := quorum_history_input(seed, 12, rules)) is not None)
            for seed, cur in islice(starts, self.N_WALKS):
                self.assertEqual(KernelWords(cur).write(), cur, "an input is not written back as it was read")
                rng = random.Random(f"walk/{seed}")
                for step in range(self.N_STEPS):
                    k = KernelWords(cur)
                    op = k.change(rng)
                    ki = k.write()
                    at = f"{V.KNOWN_RULES[rules]} walk {seed} step {step} ({op})"
                    try:
                        real.run(ki)
                        code = 0
                    except V.KernelRefusal as e:
                        code = e.code
                    try:
                        raw = build.run(ki)
                        got = 0
                    except V.KernelRefusal as e:
                        got = e.code
                    self.assertEqual(got, code, f"I10: the build and the pinned kernel admit differently at {at}")
                    if code:
                        refused.add(code)
                        continue
                    self.assertEqual(lean_checks(ki, raw), [], f"at {at}")
                    if ki != cur:
                        kept.add(op)
                    for b in raw[4:4 + len(k.cells)]:
                        bits |= b
                    cur = ki
            # the walk moved by every kind of change, reached every status and was refused for several reasons
            self.assertEqual(kept, set(KernelWords.CHANGES))
            self.assertEqual(bits, 127, "a status no state of the walk has")
            self.assertGreaterEqual(len(refused), 6, refused)

    def test_each_refusal_of_the_kernels_answers_its_own_case(self) -> None:
        """Every refusal the two rules kernels write down, on an input one step from a world both admit (`refusals`):
        the code is the one the rules name for that step, not what the pinned module happens to say. The gate and the
        twin stop most of these before a kernel sees them, so nothing else shows that the kernel would. The kernel is
        the pinned one or, with MINDS_KERNEL_WASM or MINDS_KERNEL2_WASM, a mutant built by tools/run_mutants.py."""
        builds = {V.H_LENS_KERNEL: os.environ.get("MINDS_KERNEL_WASM"),
                  V.H_LENS_KERNEL_V2: os.environ.get("MINDS_KERNEL2_WASM")}
        for rules, module in builds.items():
            if any(builds.values()) and not module:
                continue
            v2 = rules == V.H_LENS_KERNEL_V2
            build = V.KernelRunner(rules, Path(module) if module else None)
            self.addCleanup(build.close)
            world = small_world(v2).write()
            self.assertEqual(KernelWords(world).write(), world)
            self.assertEqual(lean_checks(world, build.run(world)), [], "the world every case starts from")
            for name, code, ki in refusals(v2):
                with self.subTest(rules=V.KNOWN_RULES[rules], case=name):
                    try:
                        build.run(ki)
                        got = 0
                    except V.KernelRefusal as e:
                        got = e.code
                    self.assertEqual(got, code)

    def test_every_tip_of_the_live_chain(self) -> None:
        """I9 and I10 on every tip of refs/vars/heads/minds, the chain minds governs itself with: its v1 epochs, the
        rotation to v2 in a v1 epoch (370cbf4) and the v2 epoch after it, joins included. Skipped when the chain is not
        fetched, unless MINDS_REQUIRE_CHAIN=1 (CI fetches it)."""
        repo = V.GitVarsRepo(Path(__file__).resolve().parent)
        tip = repo.ref_commit("minds")
        if tip is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":  # CI fetches the chain: a skip there would read as a pass
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            self.skipTest("refs/vars/heads/minds is not fetched in this clone")
        seen: Dict[str, int] = {}
        found: List[str] = []
        for commit in repo.commit_chain(tip):
            lens = repo.lens("minds", at=commit)
            encoding = V.KNOWN_RULES[lens["rules"]]
            seen[encoding] = seen.get(encoding, 0) + 1
            raw = kernel_runner(lens["rules"]).run(lens["kernel_input"])
            found += [f"{inv} at {commit[:10]}: {detail}" for inv, detail in lean_checks(lens["kernel_input"], raw, lens)]
        frame_prev: List = []
        for commit in repo.commit_chain(tip)[-4:]:
            found += [f"{inv} at {commit[:10]}: {detail}" for inv, detail in lean_frame_delta_checks(repo, "minds", commit, frame_prev)]
        self.assertEqual(found, [])
        self.assertEqual(set(seen), {"v1", "v2"}, f"the live chain has epochs of both rules: {seen}")

    def test_strangers_move_nothing(self) -> None:
        """I19 on random histories under both rules. The strangers must have aimed at something: enough of their edges
        and verdicts name cells of the scope itself."""
        added, aimed, moved = 0, 0, []
        for rules, seeds in ((V.H_LENS_KERNEL, 5), (V.H_LENS_KERNEL_V2, 7)):
            for seed in range(self.SEED0 + 100, self.SEED0 + 100 + seeds):
                gen, z = Gen(random.Random(seed), v2=V.KNOWN_RULES[rules] == "v2"), Stranger(random.Random(f"z{seed}"))
                with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
                    alone, beside = Interp(Path(a), rules), Interp(Path(b), rules)
                    for n in range(10):
                        ops = gen.next_commit(alone) if n else gen.genesis()
                        if not alone.exec_commit(ops):
                            continue  # a stranger's scope of a peer's name can let in a peer's cell that waits for one
                        fresh = [op["h"] for op in ops if op["op"] in ("cell", "fscope")]
                        for tries in range(4):  # the gate refuses a commit whole: a badly shaped guest is drawn again
                            guests = z.ops(beside, fresh) if n and tries < 3 else []
                            if beside.exec_commit([*ops, *guests]):
                                break
                        else:
                            moved.append(f"{V.KNOWN_RULES[rules]} seed {seed} commit {n}: refused, {beside.last_reject}")
                            break
                        added += len(guests)
                        aimed += sum(beside.meta[h]["origin"] == SCOPE for op in guests
                                     for h in sum(op.get("edges", {}).values(), []) if h in beside.meta)
                        x, y = readings(alone, list(alone.ids)), readings(beside, list(alone.ids))
                        moved += [f"{V.KNOWN_RULES[rules]} seed {seed} commit {n}: {k}: {x[k]} != {y[k]}" for k in x if x[k] != y[k]]
                        if x != y:
                            break
                    moved += alone.crashes + beside.crashes
        self.assertEqual(moved, [])
        self.assertGreater(added, 60)
        self.assertGreater(aimed, 30)

    def _explore(self, rules: bytes, n_seqs: int, n_commits: int) -> None:
        found: Dict[str, List[str]] = {}
        known_hits: Dict[str, int] = {}
        admitted_total = 0
        sample_repos = []
        for seed in range(self.SEED0, self.SEED0 + n_seqs):
            program, vs, it, tmp = generate(seed, n_commits, rules=rules)
            admitted_total += len(program)
            for inv, detail in vs:
                if is_known(inv, detail):
                    known_hits[inv] = known_hits.get(inv, 0) + 1
                else:
                    found.setdefault(inv, []).append(f"seed {seed}: {detail}")
            if len(sample_repos) < 3 and len(program) >= 6 and not vs:
                sample_repos.append((seed, tmp))
            else:
                tmp.cleanup()
        for seed, tmp in sample_repos:
            ds = hashseed_digests(Path(tmp.name))
            if len(set(ds)) != 1:
                found.setdefault("I6", []).append(f"seed {seed}: lens differs across PYTHONHASHSEED 0/1/2")
            tmp.cleanup()
        if known_hits:
            print(f"\n  known (frozen) violation classes hit: {known_hits}", file=sys.stderr)
        self.assertGreater(admitted_total, n_seqs * 3, "generator admits too few commits to be meaningful")
        self.assertEqual(found, {}, "new invariant violations (shrink with VARS1_PBT_SHRINK=1)")

    def test_cycle_witnesses_agree_with_the_model(self) -> None:
        """I12: verify_cycle and the vars1 glue give the compiled model checker's verdict on every generated case."""
        violations, counts = check_cycles(self.SEED0, int(os.environ.get("VARS1_PBT_CYCLE_TABLES", "300")))
        self.assertEqual(violations[:10], [])
        for verdict in ("P", "N", "R", "gate P", "gate N", "gate R"):
            self.assertGreater(counts.get(verdict, 0), 20, f"too few {verdict} cases to be meaningful: {counts}")
        self.assertGreater(counts.get("entry above the ceiling", 0), 20, f"the gate's own NOT_ASSESSED is exercised: {counts}")

    def test_cross_scope_lag_agrees_with_lean(self) -> None:
        """I18: `vars1exec` `"LG"` (`ExecLag.lean`) matches `vars1.lag` across 20 seeded random two-scope
        `(alpha, beta)` histories (10 v1, 10 v2) and exercises `drop-acceptance`, `invalidate-source-here`,
        `accept`, `cross-seal`, `out-of-reach`, `pinned_by`, `rests_here`, and historical `at` queries."""
        seen_follows: Set[Optional[str]] = set()
        seen_rules: Set[str] = set()
        checked = 0
        for seed in range(self.SEED0, self.SEED0 + 20):
            rng = random.Random(seed ^ 0x1A6)
            v2 = seed >= self.SEED0 + 10
            rules = V.H_LENS_KERNEL_V2 if v2 else V.H_LENS_KERNEL
            seen_rules.add("v2" if v2 else "v1")
            with tempfile.TemporaryDirectory(prefix="vars1-i18-") as td:
                path = Path(td)
                subprocess.run(["git", "-C", str(path), "init", "-q"], check=True)
                repo = MemoRepo(path)
                base_atoms = {**V.STD_SCHEMA_ATOMS, **({rules: V.RULES_ATOMS[rules]} if v2 else {})}

                def init_scope(sc: str, k_idxs: List[int], thr: int) -> Tuple[V.Cell, str]:
                    at = dict(base_atoms)
                    put = lambda b: _put(at, b)
                    pks = sorted(PKS[k] for k in k_idxs)
                    pol = put(V.atom_pol1(thr, put(V.atom_hvec(pks))))
                    sc_cell = V.Cell(
                        V.H_SCHEMA["scope"], put(V.atom_utf8(f"{sc}/SCOPE")), put(V.atom_utf8(sc)),
                        slots=(pol, pol, rules),
                    )
                    seals = [V.Seal.sign(SKS[k], sc_cell.id, sc_cell.id) for k in k_idxs[:thr]]
                    cand = repo.build_candidate_commit(sc, at, [*V.STD_SCHEMAS.values(), sc_cell], seals, parent_commit=None)
                    repo.admit_and_advance(sc, cand, expected_old=None)
                    return sc_cell, repo.ref_commit(sc)

                s_a, tip_a = init_scope("alpha", [0, 1], 1)
                s_b, tip_b = init_scope("beta", [2, 3, 4], 2)
                b_cells: List[V.Cell] = []
                b_tips: List[str] = [tip_b]
                imported: Dict[bytes, List[V.Cell]] = {}
                seq = 0

                def check_lag_pair(at_b: Optional[str] = None) -> None:
                    nonlocal checked
                    py = V.lag(repo, "alpha", repo, "beta", at=at_b)
                    ln = lean_lag(repo, "alpha", repo, "beta", at=at_b)
                    self.assertEqual(ln, py, f"seed {seed} at={at_b}")
                    for row in py["lag"]:
                        seen_follows.add(row["follow"])
                    checked += 1

                def add_beta_commit() -> None:
                    nonlocal tip_b, seq
                    seq += 1
                    at: Dict[bytes, bytes] = {}
                    put = lambda b: _put(at, b)
                    kind = rng.choice(["axiom", "dec_custom", "dec_owner", "notice", "rebind"])
                    if kind == "axiom" or not b_cells:
                        rel = [rng.choice(b_cells).id] if b_cells and rng.random() < 0.5 else []
                        c = V.Cell(
                            V.H_SCHEMA["axiom"], put(V.atom_utf8(f"beta/ax.{seq}")),
                            put(V.atom_utf8(f"b-{seq}")),
                            h_relies=put(V.atom_hvec(sorted(rel))) if rel else V.H_EMPTY,
                        )
                        signers = [2, 3]
                    elif kind in ("dec_custom", "dec_owner"):
                        pks_b = sorted([PKS[2], PKS[3], PKS[4]])
                        pol_b = put(V.atom_pol1(2, put(V.atom_hvec(pks_b))))
                        tier = V.H_OWNER if kind == "dec_owner" else V.H_PROVISIONAL
                        rel = [rng.choice(b_cells).id] if rng.random() < 0.4 else []
                        c = V.Cell(
                            V.H_SCHEMA["decision"], put(V.atom_utf8(f"beta/dec.{seq}")),
                            put(V.atom_utf8(f"dec-{seq}")),
                            h_relies=put(V.atom_hvec(sorted(rel))) if rel else V.H_EMPTY,
                            slots=(tier, V.H_EMPTY, V.H_EMPTY, pol_b),
                        )
                        signers = [2, 3]
                    elif kind == "notice":
                        tgt = rng.choice(b_cells)
                        edge_kind = rng.choice(["invalidates", "retires"])
                        signers = rng.choice([[2, 3], [2], [4]])
                        kw = {f"h_{edge_kind}": put(V.atom_hvec([tgt.id]))}
                        if edge_kind == "retires":
                            kw["h_loss"] = put(V.atom_utf8(f"loss-{seq}"))
                        c = V.Cell(V.H_SCHEMA["axiom"], put(V.atom_utf8(f"beta/not.{seq}")), put(V.atom_utf8(f"n-{seq}")), **kw)
                    else:
                        old = rng.choice(b_cells)
                        atoms_b = repo.read_cas_tree(tip_b)[0]
                        at[old.h_slot_name] = atoms_b[old.h_slot_name]
                        for sh in old.slots:
                            if sh in atoms_b:
                                at[sh] = atoms_b[sh]
                        c = V.Cell(
                            old.h_schema, old.h_slot_name, put(V.atom_utf8(f"rebind-{seq}")),
                            h_supersedes=put(V.atom_hvec([old.id])),
                            h_loss=put(V.atom_utf8(f"loss-{seq}")),
                            slots=old.slots,
                        )
                        signers = [2, 3]
                    seals = [V.Seal.sign(SKS[k], c.id, s_b.id) for k in signers]
                    try:
                        cand = repo.build_candidate_commit("beta", at, [c], seals, parent_commit=tip_b)
                        repo.admit_and_advance("beta", cand, expected_old=tip_b)
                    except V.VarsError:
                        return
                    tip_b = repo.ref_commit("beta")
                    b_cells.append(c)
                    b_tips.append(tip_b)

                def add_alpha_step() -> None:
                    nonlocal tip_a, seq
                    seq += 1
                    atoms_b, cells_b, seals_b = repo.read_cas_tree(tip_b)
                    atoms_a, cells_a, _ = repo.read_cas_tree(tip_a)
                    at: Dict[bytes, bytes] = dict(atoms_b)
                    put = lambda b: _put(at, b)
                    new_cells: List[V.Cell] = []
                    new_seals: List[V.Seal] = []
                    if s_b.id not in cells_a:
                        new_cells.append(s_b)
                        new_seals += [sv for sv in seals_b.values() if sv.h_target == s_b.id]
                    unimported = [c for c in b_cells if c.id not in cells_a]
                    if unimported and rng.random() < 0.7:
                        pick = rng.sample(unimported, k=min(len(unimported), rng.randint(1, 2)))
                        for c in pick:
                            new_cells.append(c)
                            new_seals += [sv for sv in seals_b.values() if sv.h_target == c.id]
                            if rng.random() < 0.85:
                                acc = V.Cell(
                                    V.H_SCHEMA["acceptance"], put(V.atom_utf8(f"alpha/acc.{seq}.{c.id.hex()[:6]}")),
                                    c.id, slots=(put(V.atom_utf8("beta")), s_b.id),
                                )
                                new_cells.append(acc)
                                new_seals.append(V.Seal.sign(SKS[0], acc.id, s_a.id))
                                imported.setdefault(c.id, []).append(acc)
                            if rng.random() < 0.35:
                                new_seals.append(V.Seal.sign(SKS[0], c.id, s_a.id))
                    elif imported and rng.random() < 0.4:
                        fcid = rng.choice(list(imported))
                        acc = imported[fcid][-1]
                        if rng.random() < 0.5 and acc.id in cells_a:
                            drop = V.Cell(
                                V.H_SCHEMA["axiom"], put(V.atom_utf8(f"alpha/drop.{seq}")),
                                put(V.atom_utf8(f"drop-{seq}")),
                                h_invalidates=put(V.atom_hvec([acc.id])),
                            )
                            new_cells.append(drop)
                            new_seals.append(V.Seal.sign(SKS[0], drop.id, s_a.id))
                        else:
                            loc = V.Cell(
                                V.H_SCHEMA["axiom"], put(V.atom_utf8(f"alpha/loc.{seq}")),
                                put(V.atom_utf8(f"loc-{seq}")),
                                h_relies=put(V.atom_hvec([fcid])),
                            )
                            new_cells.append(loc)
                            new_seals.append(V.Seal.sign(SKS[0], loc.id, s_a.id))
                    elif cells_a:
                        for c in b_cells:
                            if c.id in cells_a and rng.random() < 0.3:
                                new_seals.append(V.Seal.sign(SKS[0], c.id, s_a.id))
                    if not new_cells and not new_seals:
                        return
                    try:
                        cand = repo.build_candidate_commit("alpha", at, new_cells, new_seals, parent_commit=tip_a)
                        repo.admit_and_advance("alpha", cand, expected_old=tip_a)
                        tip_a = repo.ref_commit("alpha")
                    except V.VarsError:
                        return

                for step_i in range(10):
                    if step_i == 0 or rng.random() < 0.55:
                        add_beta_commit()
                    else:
                        add_alpha_step()
                    if b_cells and any(c.id in repo.lens("alpha")["cells"] for c in b_cells):
                        check_lag_pair()
                if len(b_tips) >= 2:
                    check_lag_pair(at_b=b_tips[len(b_tips) // 2])
        self.assertEqual(seen_rules, {"v1", "v2"})
        self.assertGreater(checked, 40)
        self.assertGreaterEqual(len(seen_follows), 4, f"too few lag follow modes covered: {seen_follows}")


def _make_regression(name: str, inv: str, program):
    def test(self) -> None:
        viols, _, tmp = run_program(program, shuffles=3 if inv == "I6" else 0)
        tmp.cleanup()
        self.assertEqual(viols, [], f"{name}: {inv} or another invariant violated")
    test.__name__ = f"test_regression_{name}"
    test.__doc__ = f"{inv}: shrunk counterexample {name}"
    return test


def _install_regressions() -> None:
    for name, (inv, program) in REGRESSIONS.items():
        # These shrunk counterexamples must now hold their invariant.
        setattr(TestVars1Properties, f"test_regression_{name}", _make_regression(name, inv, program))


def _lens_digest_main(repo_dir: str) -> None:
    repo = V.GitVarsRepo(repo_dir)
    print(json.dumps(lens_digest(repo.lens(SCOPE)), sort_keys=True))


def _explore_main() -> None:
    """VARS1_PBT_SHRINK=1: run seeds, shrink the first violation per invariant, print programs as JSON."""
    n = int(os.environ.get("VARS1_PBT_SEQS", "200"))
    seed0 = int(os.environ.get("VARS1_PBT_SEED", "1"))
    commits = int(os.environ.get("VARS1_PBT_COMMITS", "10"))
    seen: Dict[str, int] = {}
    for seed in range(seed0, seed0 + n):
        program, vs, _, tmp = generate(seed, commits)
        tmp.cleanup()
        firsts = {}
        for inv, detail in vs:
            firsts.setdefault(("known " if is_known(inv, detail) else "") + inv, (inv, detail))
        for key, (inv, detail) in firsts.items():
            seen[key] = seen.get(key, 0) + 1
            if seen[key] > int(os.environ.get("VARS1_PBT_PER_INV", "2")) or key.startswith("known"):
                continue
            small = shrink(program, inv)
            viols, _, t2 = run_program(small, shuffles=3 if inv == "I6" else 0)
            t2.cleanup()
            print(json.dumps({"seed": seed, "inv": inv, "detail": detail,
                              "shrunk_detail": [v[2] for v in viols if v[1] == inv][:1],
                              "program": small}), flush=True)
    print(json.dumps({"summary": seen}), flush=True)


_install_regressions()

if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--lens-digest":
        _lens_digest_main(sys.argv[2])
    elif os.environ.get("VARS1_PBT_SHRINK"):
        _explore_main()
    else:
        unittest.main(verbosity=2)
