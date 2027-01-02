#!/usr/bin/env python3
"""Conformance suite for `vars1.py` (VARS-1-SPEC.md).

Every fold and `lens()` runs the rules kernel (`kernel/lens.wasm`) and its Python twin, which must agree bit for bit;
every `lens()` is also re-run on a separate kernel instance.
Covers golden vectors, the gate's rejections, the local compute/checkpoint/verdict loop, rebinding and rollback,
foreign import and acceptance, scope rotation without retroactivity, replay trust, and all Ed25519 vectors of
`vectors/verify-sig.json` (from primitives, see vectors/SOURCE).
"""
from __future__ import annotations

import collections
import contextlib
import dataclasses
import hashlib
import io
import importlib.util
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from itertools import combinations
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT_DIR))

import sigma_glyph as SG  # noqa: E402
import sigma_resume as SR  # noqa: E402
import vars1 as V  # noqa: E402


SK = {name: bytes([i + 1]) * 32 for i, name in enumerate(("a", "b", "c", "p", "q"))}
SK["m"] = b"\x07" * 32
PK = {name: V.ed25519_pubkey(key) for name, key in SK.items()}


class SmallChain:
    """A chain of named keys through the real gate, for tests about who can change a status."""

    def __init__(self, repo, scope, members, adm, acc, rules):
        self.repo, self.scope = repo, scope
        atoms = dict(V.STD_SCHEMA_ATOMS)
        keys = self.put(atoms, V.atom_hvec(sorted(PK[m] for m in members)))
        if rules == V.H_LENS_KERNEL_V2:
            atoms[rules] = (ROOT_DIR / "kernel2" / "lens2.wasm").read_bytes()
        self.s = V.Cell(h_schema=V.H_SCHEMA["scope"], h_slot_name=self.put(atoms, V.atom_utf8(f"{scope}/SCOPE")),
                        h_payload=self.put(atoms, V.atom_utf8(scope)),
                        slots=(self.put(atoms, V.atom_pol1(adm, keys)), self.put(atoms, V.atom_pol1(acc, keys)), rules))
        cells = [*V.STD_SCHEMAS.values(), self.s]
        seals = [V.Seal.sign(SK[m], self.s.id, self.s.id) for m in members[:adm]]
        c = repo.build_candidate_commit(scope, atoms, cells, seals, parent_commit=None)
        repo.admit_and_advance(scope, c, expected_old=None)

    @classmethod
    def attach(cls, repo, scope, scope_id):
        """The handle of a chain that exists."""
        ch = cls.__new__(cls)
        ch.repo, ch.scope = repo, scope
        ch.s = repo.lens(scope)["cells"][scope_id]
        return ch

    @staticmethod
    def put(atoms, raw):
        h = V.sha256(raw)
        atoms[h] = raw
        return h

    @property
    def tip(self):
        return self.repo.ref_commit(self.scope)

    def commit(self, atoms, cells, signers):
        """`signers`: (key name, cell) pairs."""
        tip = self.tip
        c = self.repo.build_candidate_commit(self.scope, atoms, cells,
                                             [V.Seal.sign(SK[k], x.id, self.s.id) for k, x in signers], parent_commit=tip)
        self.repo.admit_and_advance(self.scope, c, expected_old=tip)

    def lens(self):
        return self.repo.lens(self.scope)

    def has_atom(self, h):
        return h in self.lens()["atoms"]

    def repo_atom(self, h):
        return self.lens()["atoms"][h]

    def _relies(self, atoms, relies):
        return {"h_relies": self.put(atoms, V.atom_hvec(sorted(relies)))} if relies else {}

    def axiom(self, name, atoms, relies=()):
        return V.Cell(V.H_SCHEMA["axiom"], self.put(atoms, V.atom_utf8(f"{self.scope}/{name}")),
                      self.put(atoms, V.atom_utf8(name)), **self._relies(atoms, relies))

    def decision(self, name, atoms, policy, relies=(), tier=V.H_PROVISIONAL):
        atoms[tier] = V.atom_utf8("provisional" if tier == V.H_PROVISIONAL else "owner")
        return V.Cell(V.H_SCHEMA["decision"], self.put(atoms, V.atom_utf8(f"{self.scope}/{name}")),
                      self.put(atoms, V.atom_utf8(name)), slots=(tier, V.H_EMPTY, V.H_EMPTY, policy),
                      **self._relies(atoms, relies))

    def verdict(self, name, atoms, on, code, verifier, relies=()):
        atoms[code] = V.atom_utf8({V.H_ATTESTED: "ATTESTED", V.H_VERDICT_INVALID: "INVALID"}[code])
        return V.Cell(V.H_SCHEMA["verdict"], self.put(atoms, V.atom_utf8(f"{self.scope}/{name}")), on,
                      h_attests=self.put(atoms, V.atom_hvec([on])),
                      slots=(V.H_EMPTY, code, self.put(atoms, V.atom_utf8(verifier))), **self._relies(atoms, relies))

    def policy(self, atoms, threshold, members):
        return self.put(atoms, V.atom_pol1(threshold, self.put(atoms, V.atom_hvec(sorted(PK[m] for m in members)))))


class KernelCheckedRepo(V.GitVarsRepo):
    """Every lens() is re-run on a separate instance of the rules it names (kernel/lens.wasm, or kernel2/lens2.wasm
    for a v2 epoch): Passes 1-2 must reproduce."""

    runners: "dict[bytes, V.KernelRunner]" = {}

    def lens(self, scope: str, at=None):
        out = super().lens(scope, at=at)
        if out["rules"] not in KernelCheckedRepo.runners:
            KernelCheckedRepo.runners[out["rules"]] = V.KernelRunner(out["rules"])
        for cid, bits in KernelCheckedRepo.runners[out["rules"]].statuses(out).items():
            for name, val in bits.items():
                if out[name][cid] != val:
                    raise AssertionError(f"kernel disagrees on {name} of {cid.hex()[:12]}: python={out[name][cid]} wasm={val}")
        return out


class TestVars1Conformance(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.repo_path = Path(self.tmp.name)
        subprocess.run(["git", "-C", str(self.repo_path), "init", "-q"], check=True)
        subprocess.run(["git", "-C", str(self.repo_path), "config", "user.name", "vars-test"], check=True)
        subprocess.run(["git", "-C", str(self.repo_path), "config", "user.email", "vars@test.local"], check=True)
        # no background gc: a detached `gc --auto` writing objects races the directory's removal (CI, test 77)
        subprocess.run(["git", "-C", str(self.repo_path), "config", "gc.auto", "0"], check=True)
        # and none that gc.auto does not stop: git still starts `maintenance run --auto --detach` (test 18c, 2026-12-23)
        subprocess.run(["git", "-C", str(self.repo_path), "config", "maintenance.auto", "false"], check=True)
        self.repo = KernelCheckedRepo(self.repo_path)

        # Deterministic Ed25519 keys for actors k1, k2, peerB
        self.sk1 = b"\x01" * 32
        self.pk1 = V.ed25519_pubkey(self.sk1)
        self.sk2 = b"\x02" * 32
        self.pk2 = V.ed25519_pubkey(self.sk2)
        self.sk_peer = b"\x03" * 32
        self.pk_peer = V.ed25519_pubkey(self.sk_peer)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _put_atom(self, atoms: dict[bytes, bytes], raw: bytes) -> bytes:
        h = V.sha256(raw)
        atoms[h] = raw
        return h

    def _bootstrap_genesis(
        self, scope: str = "core", adm_threshold: int = 1, acc_threshold: int = 2
    ) -> tuple[str, V.Cell, dict[bytes, bytes]]:
        atoms = dict(V.STD_SCHEMA_ATOMS)
        cells = list(V.STD_SCHEMAS.values())

        h_pks = self._put_atom(atoms, V.atom_hvec([self.pk1, self.pk2]))
        h_adm_pol = self._put_atom(atoms, V.atom_pol1(adm_threshold, h_pks))
        h_acc_pol = self._put_atom(atoms, V.atom_pol1(acc_threshold, h_pks))
        h_rules = V.H_LENS_KERNEL
        h_scope_str = self._put_atom(atoms, V.atom_utf8(scope))
        h_scope_slot = self._put_atom(atoms, V.atom_utf8(f"{scope}/SCOPE"))

        s0 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=h_scope_slot,
            h_payload=h_scope_str,
            slots=(h_adm_pol, h_acc_pol, h_rules),
        )
        cells.append(s0)
        seals = [V.Seal.sign(self.sk1, s0.id, s0.id)]
        if adm_threshold >= 2:
            seals.append(V.Seal.sign(self.sk2, s0.id, s0.id))
        c0 = self.repo.build_candidate_commit(scope, atoms, cells, seals, parent_commit=None)
        self.repo.admit_and_advance(scope, c0, expected_old=None)
        return c0, s0, atoms

    def test_01_golden_test_vectors(self) -> None:
        self.assertEqual(V.H_EMPTY.hex(), "f7607964cdb9f811072ded78efc20c622f54483eb7b101da5605329dc908872e")
        self.assertEqual(V.H_META_SCHEMA.hex(), "7f0f250c08d367c8f2ba2c3b700f1a9bacbb44c240dade81c5c39c9ea7f9f15e")
        self.assertEqual(V.H_ZERO.hex(), "bd8ce1f0a5c552141dc052a9b66a200003a1b34dbf947dea1c1e32b9969cfe3c")
        self.assertEqual(V.H_ATTESTED.hex(), "7e5f2fdf987cac883a0453016a9541553d700e3a6f3a807839f22d5ca07b802c")
        self.assertEqual(V.H_LENS_KERNEL.hex(), "874e714dd14e6d7c144a4c377ae649f4124ea3788b17fa1ff86cf1be8a168ecb")
        self.assertEqual(V.sha256((ROOT_DIR / "kernel" / "lens.wasm").read_bytes()), V.H_LENS_KERNEL)
        # The spec's schema table and intrinsic constants are the code's, digit for digit
        spec = (ROOT_DIR / "VARS-1-SPEC.md").read_text(encoding="utf-8")
        rows = dict(re.findall(r"^\| ([a-z_]+) \|[^\n]*\| `([0-9a-f]{64})` \|$", spec, re.M))
        self.assertEqual({k: rows.get(k) for k in V.H_SCHEMA}, {k: h.hex() for k, h in V.H_SCHEMA.items()})
        consts = dict(re.findall(r"^\| `(H_[A-Z_]+)` \|[^\n]*\| `([0-9a-f]{64})` \|$", spec, re.M))
        self.assertEqual({k: getattr(V, k).hex() for k in consts}, consts)
        self.assertIn(V.H_LENS_KERNEL.hex(), spec)
        self.assertEqual(
            V.H_SCHEMA["axiom"].hex(),
            "aaf70509e078bf1f833492eb82a116e4122232d424cf1668c05a9dd25855dcda",
        )

        # Golden POL1 vector
        pk_ones = b"\x11" * 32
        hvec_ones = V.atom_hvec([pk_ones])
        h_hvec_ones = V.sha256(hvec_ones)
        self.assertEqual(h_hvec_ones.hex(), "15baf6a69e23659232b311b8a21e4887679b7227e7a03dd6c44f8d5dfaa7c272")
        pol_ones = V.atom_pol1(1, h_hvec_ones)
        self.assertEqual(
            V.sha256(pol_ones).hex(),
            "3f1aa0efab0a4dea5ba6047f83f992ec7e60d44b84cd0577abf77446d17dfd93",
        )

        # Golden Environment & ComputationRoot bit-identity with sigma_resume.py
        env_raw = V.atom_environment([])
        env_id = V.sha256(env_raw)
        self.assertEqual(env_id.hex(), "ee0093e760094c3f2d459b2c1ed1f95c4fbfb2a93288a0e0cadeb7903b1ec857")
        sr_env = SR.Environment([], {})
        self.assertEqual(env_id.hex(), sr_env.environment_id)

        root_raw = V.atom_computation_root(V.H_I, env_id)
        comp_id = V.sha256(root_raw)
        self.assertEqual(comp_id.hex(), "495465d6705698e69733b0c65e40c84d920d648d559ead629770e007b8c6cf2b")
        _, sr_cid = SR.root(V.H_I, sr_env)
        self.assertEqual(comp_id.hex(), sr_cid)

    def test_02_local_loop_rebinding_rollback_import_rotation(self) -> None:
        c0, s0, _ = self._bootstrap_genesis("core")

        # --- Step 1: S1 Local Loop (Term `APPLY(I, K)` reduces to `K` in 2 steps costing 4 ATP) ---
        app_ik_bytes = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
        h_app_ik = V.sha256(app_ik_bytes)
        sr_env = SR.Environment([h_app_ik], {h_app_ik: app_ik_bytes})
        _, cid_hex = SR.root(h_app_ik, sr_env)
        comp_id = bytes.fromhex(cid_hex)

        atoms1: dict[bytes, bytes] = {}
        self._put_atom(atoms1, app_ik_bytes)
        h_env = self._put_atom(atoms1, V.atom_environment([h_app_ik]))
        h_root = self._put_atom(atoms1, V.atom_computation_root(h_app_ik, h_env))
        self.assertEqual(h_root, comp_id)

        v1 = V.Cell(
            h_schema=V.H_SCHEMA["computation"],
            h_slot_name=self._put_atom(atoms1, V.atom_utf8("core/comp.v1")),
            h_payload=comp_id,
        )
        h_rel_v1 = self._put_atom(atoms1, V.atom_hvec([v1.id]))
        k1 = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms1, V.atom_utf8("core/contract.k1")),
            h_payload=self._put_atom(atoms1, V.atom_utf8("APPLY(I, K) must reduce to K")),
            h_relies=h_rel_v1,
            slots=(
                self._put_atom(atoms1, V.atom_utf8("provisional")),
                comp_id,
                V.H_K,
                V.H_EMPTY,
            ),
        )

        ckpt0_doc, ckpt0_id, sb0 = SR.start(cid_hex, h_app_ik)
        res_paused = SR.advance(ckpt0_doc, ckpt0_id, sb0, sr_env, additional_credit=0)
        self.assertEqual(res_paused.outcome, SR.PAUSED)
        h_sb_paused = self._put_atom(atoms1, res_paused.state_bytes)

        ckpt1 = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms1, V.atom_utf8("core/ckpt.1")),
            h_payload=h_sb_paused,
            h_relies=h_rel_v1,
            slots=(
                comp_id,
                self._put_atom(atoms1, V.atom_u64(0)),
                self._put_atom(atoms1, V.atom_u64(0)),
                self._put_atom(atoms1, V.atom_u64(res_paused.checkpoint["peak_semantic_size"])),
                self._put_atom(atoms1, V.atom_utf8("PAUSED")),
                self._put_atom(atoms1, V.atom_u64(0)),
            ),
        )
        seals1 = [
            V.Seal.sign(self.sk1, v1.id, s0.id),
            V.Seal.sign(self.sk1, k1.id, s0.id),
            V.Seal.sign(self.sk1, ckpt1.id, s0.id),
        ]
        c1 = self.repo.build_candidate_commit("core", atoms1, [v1, k1, ckpt1], seals1, parent_commit=c0)
        self.repo.admit_and_advance("core", c1, expected_old=c0)

        lens1 = self.repo.lens("core")
        self.assertTrue(lens1["provisional"][k1.id])
        self.assertFalse(lens1["settled"][k1.id])

        # Advance sigma_resume with credit = 10 -> reaches NORMAL_FORM = H_K!
        res_nf = SR.advance(res_paused.checkpoint, res_paused.checkpoint_id, res_paused.state_bytes, sr_env, additional_credit=10)
        self.assertEqual(res_nf.outcome, SR.NORMAL_FORM)
        _, nf_term_hash = V.sgs1_term_hash(res_nf.state_bytes)
        self.assertEqual(nf_term_hash, V.H_K)

        atoms2: dict[bytes, bytes] = {}
        h_sb_nf = self._put_atom(atoms2, res_nf.state_bytes)
        ckpt2 = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms2, V.atom_utf8("core/ckpt.2")),
            h_payload=h_sb_nf,
            h_relies=self._put_atom(atoms2, V.atom_hvec([v1.id, ckpt1.id])),
            slots=(
                comp_id,
                self._put_atom(atoms2, V.atom_u64(10)),
                self._put_atom(atoms2, V.atom_u64(res_nf.checkpoint["spent_total"])),
                self._put_atom(atoms2, V.atom_u64(res_nf.checkpoint["peak_semantic_size"])),
                self._put_atom(atoms2, V.atom_utf8("NORMAL_FORM")),
                self._put_atom(atoms2, V.atom_u64(res_nf.checkpoint["transition_claim"]["actions"])),
            ),
        )
        verdict1 = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms2, V.atom_utf8("core/verdict.k1")),
            h_payload=k1.id,
            h_relies=self._put_atom(atoms2, V.atom_hvec([ckpt2.id])),
            h_attests=self._put_atom(atoms2, V.atom_hvec([k1.id])),
            slots=(
                ckpt2.id,
                self._put_atom(atoms2, V.atom_utf8("REPLAYED")),
                self._put_atom(atoms2, V.atom_utf8(SR.VERIFIER_ID)),
            ),
        )
        seals2 = [
            V.Seal.sign(self.sk1, ckpt2.id, s0.id),
            V.Seal.sign(self.sk1, verdict1.id, s0.id),
        ]
        c2 = self.repo.build_candidate_commit("core", atoms2, [ckpt2, verdict1], seals2, parent_commit=c1)
        self.repo.admit_and_advance("core", c2, expected_old=c1)

        lens2 = self.repo.lens("core")
        self.assertTrue(lens2["settled"][k1.id], "K1 must be Settled after REPLAYED verdict on NORMAL_FORM==H_K")
        self.assertFalse(lens2["provisional"][k1.id])

        # --- Step 2: Chained Supersession (`V3 supersedes V2 supersedes V1`) ---
        atoms3: dict[bytes, bytes] = {}
        v2 = V.Cell(
            h_schema=V.H_SCHEMA["computation"],
            h_slot_name=self._put_atom(atoms3, V.atom_utf8("core/comp.v1")),
            h_payload=comp_id,
            h_supersedes=self._put_atom(atoms3, V.atom_hvec([v1.id])),
            h_loss=self._put_atom(atoms3, V.atom_utf8("replaced V1 with V2")),
        )
        v3 = V.Cell(
            h_schema=V.H_SCHEMA["computation"],
            h_slot_name=self._put_atom(atoms3, V.atom_utf8("core/comp.v1")),
            h_payload=comp_id,
            h_supersedes=self._put_atom(atoms3, V.atom_hvec([v2.id])),
            h_loss=self._put_atom(atoms3, V.atom_utf8("replaced V2 with V3")),
        )
        seals3 = [
            V.Seal.sign(self.sk1, v2.id, s0.id),
            V.Seal.sign(self.sk1, v3.id, s0.id),
        ]
        c3 = self.repo.build_candidate_commit("core", atoms3, [v2, v3], seals3, parent_commit=c2)
        self.repo.admit_and_advance("core", c3, expected_old=c2)

        lens3 = self.repo.lens("core")
        self.assertTrue(lens3["superseded"][v1.id], "V1 must remain Superseded when V3 supersedes V2")
        self.assertTrue(lens3["superseded"][v2.id])
        self.assertTrue(lens3["active"][v3.id])
        self.assertFalse(lens3["active"][v1.id], "V1 must NOT resurrect!")
        self.assertTrue(lens3["stale"][k1.id], "K1 relying on superseded V1 must become Stale")

        # --- Step 4: Counterexample Verdict invalidating V3 -> V2 returns to Active, V1 stays Superseded ---
        atoms4: dict[bytes, bytes] = {}
        verdict_inv = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms4, V.atom_utf8("core/verdict.inv.v3")),
            h_payload=v3.id,
            h_invalidates=self._put_atom(atoms4, V.atom_hvec([v3.id])),
            slots=(
                V.H_EMPTY,
                self._put_atom(atoms4, V.atom_utf8("INVALID")),
                self._put_atom(atoms4, V.atom_utf8(SR.VERIFIER_ID)),
            ),
        )
        c4 = self.repo.build_candidate_commit(
            "core", atoms4, [verdict_inv], [V.Seal.sign(self.sk1, verdict_inv.id, s0.id)], parent_commit=c3
        )
        self.repo.admit_and_advance("core", c4, expected_old=c3)

        lens4 = self.repo.lens("core")
        self.assertTrue(lens4["invalidated"][v3.id])
        self.assertFalse(lens4["active"][v3.id])
        self.assertTrue(lens4["active"][v2.id], "V2 must return to Active when V3 is Invalidated")
        self.assertTrue(lens4["superseded"][v1.id], "V1 must stay Superseded by V2")

        # --- Step 3: S2 Foreign Import (with self-sealed foreign SCOPE) & 2-of-2 Detached Seal Quorum ---
        atoms5: dict[bytes, bytes] = {}
        h_peer_pks = self._put_atom(atoms5, V.atom_hvec([self.pk_peer]))
        h_peer_pol = self._put_atom(atoms5, V.atom_pol1(1, h_peer_pks))
        s_peer = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms5, V.atom_utf8("peerB/SCOPE")),
            h_payload=self._put_atom(atoms5, V.atom_utf8("peerB")),
            slots=(h_peer_pol, h_peer_pol, V.H_LENS_KERNEL),
        )
        seal_s_peer = V.Seal.sign(self.sk_peer, s_peer.id, s_peer.id)
        foreign_ax = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms5, V.atom_utf8("peerB/foreign.axiom")),
            h_payload=self._put_atom(atoms5, V.atom_utf8("Foreign theorem from peerB")),
        )
        foreign_seal = V.Seal.sign(self.sk_peer, foreign_ax.id, s_peer.id)
        acc_cell = V.Cell(
            h_schema=V.H_SCHEMA["acceptance"],
            h_slot_name=self._put_atom(atoms5, V.atom_utf8("core/accept.peerB")),
            h_payload=foreign_ax.id,
            slots=(self._put_atom(atoms5, V.atom_utf8("peerB")), s_peer.id),
        )
        # First commit with only 1 seal (sk1) on acc_cell -> threshold is 2, so NOT yet Accepted!
        seal_acc_1 = V.Seal.sign(self.sk1, acc_cell.id, s0.id)
        c5 = self.repo.build_candidate_commit(
            "core", atoms5, [s_peer, foreign_ax, acc_cell], [seal_s_peer, foreign_seal, seal_acc_1], parent_commit=c4
        )
        self.repo.admit_and_advance("core", c5, expected_old=c4)

        lens5 = self.repo.lens("core")
        self.assertFalse(lens5["accepted"][foreign_ax.id], "1-of-2 acceptance seal must not accept foreign cell")
        self.assertFalse(lens5["active"][foreign_ax.id])

        # Second signer (sk2) adds detached SEAL on the EXACT SAME acc_cell.id!
        seal_acc_2 = V.Seal.sign(self.sk2, acc_cell.id, s0.id)
        c6 = self.repo.build_candidate_commit("core", {}, [], [seal_acc_2], parent_commit=c5)
        self.repo.admit_and_advance("core", c6, expected_old=c5)

        lens6 = self.repo.lens("core")
        self.assertTrue(lens6["accepted"][foreign_ax.id], "2-of-2 detached seals on acc_cell must accept foreign cell")
        self.assertTrue(lens6["active"][foreign_ax.id])
        self.assertFalse(lens6["stale"][foreign_ax.id])

        # --- Step 5: Non-Retroactive Scope Rotation ---
        atoms7: dict[bytes, bytes] = {}
        h_pks_only1 = self._put_atom(atoms7, V.atom_hvec([self.pk1]))
        h_pol_only1 = self._put_atom(atoms7, V.atom_pol1(1, h_pks_only1))
        s1 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms7, V.atom_utf8("core/SCOPE")),
            h_payload=self._put_atom(atoms7, V.atom_utf8("core")),
            h_supersedes=self._put_atom(atoms7, V.atom_hvec([s0.id])),
            h_loss=self._put_atom(atoms7, V.atom_utf8("rotated out pk2")),
            slots=(h_pol_only1, h_pol_only1, V.H_LENS_KERNEL),
        )
        c7 = self.repo.build_candidate_commit(
            "core", atoms7, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], parent_commit=c6
        )
        self.repo.admit_and_advance("core", c7, expected_old=c6)

        lens7 = self.repo.lens("core")
        self.assertTrue(
            lens7["accepted"][foreign_ax.id],
            "rotating pk2 out in S1 must NOT retroactively dissolve acceptance latched under S0",
        )
        self.assertTrue(lens7["active"][s1.id])
        self.assertTrue(lens7["superseded"][s0.id])

        # Verify pk2 can no longer sign new transitions under S1
        atoms8: dict[bytes, bytes] = {}
        bad_ax = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms8, V.atom_utf8("core/bad.axiom")),
            h_payload=self._put_atom(atoms8, V.atom_utf8("signed by rotated-out pk2")),
        )
        c8_bad = self.repo.build_candidate_commit(
            "core", atoms8, [bad_ax], [V.Seal.sign(self.sk2, bad_ax.id, s1.id)], parent_commit=c7
        )
        with self.assertRaisesRegex(V.VarsError, "Local seal signer not in active SCOPE policy"):
            self.repo.admit_and_advance("core", c8_bad, expected_old=c7)

    def test_03_gate_rejects_malformed_commits(self) -> None:
        c0, s0, _ = self._bootstrap_genesis("core")

        # Mutant : Replace a 100644 CAS blob with a 120000 symlink (typechange `T`)
        hx = s0.id.hex()
        c_symlink = self.repo.build_candidate_commit(
            "core",
            {},
            [],
            [],
            parent_commit=c0,
            extra_tree_entries=[("120000", "blob", f"cas/cells/{hx[:2]}/{hx[2:]}", b"/etc/passwd")],
        )
        # a typechange breaks append-only, the mode rule and the content hash at once: any layer may refuse it
        with self.assertRaisesRegex(V.VarsError, "Check #2 failed|a chain commit only adds objects|non-100644 mode|CAS SHA-256 mismatch"):
            self.repo.admit_and_advance("core", c_symlink, expected_old=c0)

        # A commit that only deletes an orphan atom breaks no rule but append-only. Five layers refuse it (Check #2,
        # the delta reader's status and mode checks, then the read of the deleted entry itself), so no mutant of one
        # guard, or of all three guards, admits it: append-only is held by how a chain is read (gate.append-only)
        orphan: dict[bytes, bytes] = {}
        h_orphan = self._put_atom(orphan, V.atom_utf8("an atom nothing names"))
        c_orphan = self.repo.build_candidate_commit("core", orphan, [], [], parent_commit=c0)
        self.repo.admit_and_advance("core", c_orphan, expected_old=c0)
        git = lambda *a, **k: subprocess.run(["git", "-C", str(self.repo_path), *a], check=True, capture_output=True,
                                             text=True, **k).stdout.strip()
        with tempfile.TemporaryDirectory() as d:
            env = dict(os.environ, GIT_INDEX_FILE=os.path.join(d, "index"))
            git("read-tree", c_orphan, env=env)
            git("rm", "--cached", "-q", f"cas/atoms/{h_orphan.hex()[:2]}/{h_orphan.hex()[2:]}", env=env)
            c_deleted = git("commit-tree", git("write-tree", env=env), "-p", c_orphan, "-m", "delete an atom")
        with self.assertRaises(V.VarsError):
            self.repo.admit_and_advance("core", c_deleted, expected_old=c_orphan)
        self.assertEqual(self.repo.ref_commit("core"), c_orphan)
        c0 = c_orphan  # the cases below build on the chain as it stands

        # Mutant : Add a cell referencing a non-existent payload atom hash
        atoms_m2: dict[bytes, bytes] = {}
        h_slot = self._put_atom(atoms_m2, V.atom_utf8("core/missing.payload"))
        missing_atom_h = b"\x99" * 32
        cell_m2 = V.Cell(h_schema=V.H_SCHEMA["axiom"], h_slot_name=h_slot, h_payload=missing_atom_h)
        c_m2 = self.repo.build_candidate_commit(
            "core", atoms_m2, [cell_m2], [V.Seal.sign(self.sk1, cell_m2.id, s0.id)], parent_commit=c0
        )
        with self.assertRaisesRegex(V.VarsError, "Check #4 failed: H_payload missing"):
            self.repo.admit_and_advance("core", c_m2, expected_old=c0)

        # Mutant : UTF8 atom with leading/trailing whitespace must be refused
        with self.assertRaisesRegex(V.VarsError, "leading or trailing ASCII whitespace"):
            V.atom_utf8("untrimmed\n")

        # Mutant : VERDICT with H_EMPTY checkpoint claiming H_REPLAYED must be refused
        atoms_m4: dict[bytes, bytes] = {}
        ax = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_m4, V.atom_utf8("core/ax.1")),
            h_payload=self._put_atom(atoms_m4, V.atom_utf8("axiom statement")),
        )
        bad_verdict = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms_m4, V.atom_utf8("core/verdict.bad")),
            h_payload=ax.id,
            slots=(
                V.H_EMPTY,
                self._put_atom(atoms_m4, V.atom_utf8("REPLAYED")),
                self._put_atom(atoms_m4, V.atom_utf8("verifier-1")),
            ),
        )
        c_m4 = self.repo.build_candidate_commit(
            "core",
            atoms_m4,
            [ax, bad_verdict],
            [V.Seal.sign(self.sk1, ax.id, s0.id), V.Seal.sign(self.sk1, bad_verdict.id, s0.id)],
            parent_commit=c0,
        )
        with self.assertRaisesRegex(V.VarsError, "VERDICT with H_EMPTY checkpoint must use H_ATTESTED"):
            self.repo.admit_and_advance("core", c_m4, expected_old=c0)

        # Mutant : Compare-and-swap failure when expected_old is stale
        with self.assertRaisesRegex(V.VarsError, "CAS ref mismatch"):
            self.repo.admit_and_advance("core", c0, expected_old="0" * 40)

    def test_04_scope_epochs_forged_checkpoints_foreign_scopes(self) -> None:
        """Scope epochs, forged checkpoints, unsealed schemas, edge typing, stale acceptance, foreign scopes."""
        # Bootstrap scope `gov` with 2-of-2 admission policy {pk1, pk2} and 1-of-2 acceptance policy
        c0, s0, _ = self._bootstrap_genesis("gov", adm_threshold=2, acc_threshold=1)

        # --- Double SCOPE rotation in a single commit must be atomically rejected ---
        atoms_cv2: dict[bytes, bytes] = {}
        h_pks1 = self._put_atom(atoms_cv2, V.atom_hvec([self.pk1]))
        h_pol1 = self._put_atom(atoms_cv2, V.atom_pol1(1, h_pks1))
        h_sup_s0 = self._put_atom(atoms_cv2, V.atom_hvec([s0.id]))
        s_fork1 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_cv2, V.atom_utf8("gov/SCOPE")),
            h_payload=self._put_atom(atoms_cv2, V.atom_utf8("gov")),
            h_supersedes=h_sup_s0,
            h_loss=self._put_atom(atoms_cv2, V.atom_utf8("fork rotation 1")),
            slots=(h_pol1, h_pol1, V.H_LENS_KERNEL),
        )
        s_fork2 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_cv2, V.atom_utf8("gov/SCOPE")),
            h_payload=self._put_atom(atoms_cv2, V.atom_utf8("gov")),
            h_supersedes=h_sup_s0,
            h_loss=self._put_atom(atoms_cv2, V.atom_utf8("fork rotation 2")),
            slots=(h_pol1, h_pol1, V.H_LENS_KERNEL),
        )
        c_cv2 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv2,
            [s_fork1, s_fork2],
            [
                V.Seal.sign(self.sk1, s_fork1.id, s0.id),
                V.Seal.sign(self.sk2, s_fork1.id, s0.id),
                V.Seal.sign(self.sk1, s_fork2.id, s0.id),
                V.Seal.sign(self.sk2, s_fork2.id, s0.id),
            ],
            parent_commit=c0,
        )
        with self.assertRaisesRegex(V.VarsError, "multiple local schema.scope cells"):
            self.repo.admit_and_advance("gov", c_cv2, expected_old=c0)

        # --- Old partial signature must NOT gain retroactive quorum after scope rotation ---
        atoms_t1: dict[bytes, bytes] = {}
        v_owner = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms_t1, V.atom_utf8("gov/contract.owner")),
            h_payload=self._put_atom(atoms_t1, V.atom_utf8("Owner contract V")),
            slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        w_replace = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms_t1, V.atom_utf8("gov/contract.owner")),
            h_payload=self._put_atom(atoms_t1, V.atom_utf8("Replacement contract W")),
            h_supersedes=self._put_atom(atoms_t1, V.atom_hvec([v_owner.id])),
            h_loss=self._put_atom(atoms_t1, V.atom_utf8("attempt to replace V with only 1-of-2 seal")),
            slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        # In T1 under S0 (2-of-2), W only gets 1 seal (from sk1), which is < 2!
        c_t1 = self.repo.build_candidate_commit(
            "gov",
            atoms_t1,
            [v_owner, w_replace],
            [
                V.Seal.sign(self.sk1, v_owner.id, s0.id),
                V.Seal.sign(self.sk2, v_owner.id, s0.id),
                V.Seal.sign(self.sk1, w_replace.id, s0.id),
            ],
            parent_commit=c0,
        )
        self.repo.admit_and_advance("gov", c_t1, expected_old=c0)
        lens_t1 = self.repo.lens("gov")
        self.assertTrue(lens_t1["active"][v_owner.id], "V must remain Active under S0 (W has only 1-of-2 seal)")
        self.assertFalse(lens_t1["superseded"][v_owner.id])

        # In T2, legitimately rotate S0 -> S1 (1-of-1 {pk1}) with both sk1 and sk2 seals
        c_t2 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv2,
            [s_fork1],
            [V.Seal.sign(self.sk1, s_fork1.id, s0.id), V.Seal.sign(self.sk2, s_fork1.id, s0.id)],
            parent_commit=c_t1,
        )
        self.repo.admit_and_advance("gov", c_t2, expected_old=c_t1)

        # In T3 under S1 (1-of-1 {pk1}), add a benign axiom and verify W's old S0 seal did NOT retroactively supersede V!
        atoms_t3: dict[bytes, bytes] = {}
        benign_ax = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_t3, V.atom_utf8("gov/benign")),
            h_payload=self._put_atom(atoms_t3, V.atom_utf8("benign")),
        )
        c_t3 = self.repo.build_candidate_commit(
            "gov", atoms_t3, [benign_ax], [V.Seal.sign(self.sk1, benign_ax.id, s_fork1.id)], parent_commit=c_t2
        )
        self.repo.admit_and_advance("gov", c_t3, expected_old=c_t2)

        lens_t3 = self.repo.lens("gov")
        self.assertTrue(
            lens_t3["active"][v_owner.id],
            "old SEAL(W, S0, sk1) must NOT gain retroactive quorum when S1 lowers threshold to 1-of-1!",
        )
        self.assertFalse(lens_t3["superseded"][v_owner.id])

        # --- Forged terminal CHECKPOINT claiming K for ComputationRoot(I) must be rejected ---
        atoms_cv4: dict[bytes, bytes] = {}
        h_env_empty = self._put_atom(atoms_cv4, V.atom_environment([]))
        h_root_i = self._put_atom(atoms_cv4, V.atom_computation_root(V.H_I, h_env_empty))
        # Forged SGS1 state claiming computation_id = h_root_i, but encoding term K instead of I!
        forged_sgs1 = b"SGS1" + h_root_i + b"L" + V.sha256(b"K")
        h_forged_sgs1 = self._put_atom(atoms_cv4, forged_sgs1)
        forged_ckpt = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms_cv4, V.atom_utf8("gov/ckpt.forged")),
            h_payload=h_forged_sgs1,
            slots=(
                h_root_i,
                self._put_atom(atoms_cv4, V.atom_u64(0)),
                self._put_atom(atoms_cv4, V.atom_u64(0)),
                self._put_atom(atoms_cv4, V.atom_u64(1)),
                self._put_atom(atoms_cv4, V.atom_utf8("NORMAL_FORM")),
                self._put_atom(atoms_cv4, V.atom_u64(0)),
            ),
        )
        c_cv4 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv4,
            [forged_ckpt],
            [V.Seal.sign(self.sk1, forged_ckpt.id, s_fork1.id)],
            parent_commit=c_t3,
        )
        with self.assertRaisesRegex(V.VarsError, "forged checkpoint state_bytes"):
            self.repo.admit_and_advance("gov", c_cv4, expected_old=c_t3)

        # --- Unsealed custom META_SCHEMA cell must be rejected ---
        atoms_cv5: dict[bytes, bytes] = {}
        custom_schema = V.Cell(
            h_schema=V.H_META_SCHEMA,
            h_slot_name=self._put_atom(atoms_cv5, V.atom_utf8("gov/schema.custom")),
            h_payload=V.H_EMPTY,
            slots=(self._put_atom(atoms_cv5, V.atom_utf8("custom_field:utf8")),),
        )
        c_cv5_unsealed = self.repo.build_candidate_commit(
            "gov", atoms_cv5, [custom_schema], [], parent_commit=c_t3
        )
        with self.assertRaisesRegex(V.VarsError, "New local cell .* lacks a valid Seal"):
            self.repo.admit_and_advance("gov", c_cv5_unsealed, expected_old=c_t3)

        # --- Atom in H_relies HVEC or cross-schema H_supersedes must be rejected ---
        atoms_cv6: dict[bytes, bytes] = {}
        bad_relies_cell = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_cv6, V.atom_utf8("gov/bad.relies")),
            h_payload=self._put_atom(atoms_cv6, V.atom_utf8("relies on Atom H_I")),
            h_relies=self._put_atom(atoms_cv6, V.atom_hvec([V.H_I])),
        )
        c_cv6 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv6,
            [bad_relies_cell],
            [V.Seal.sign(self.sk1, bad_relies_cell.id, s_fork1.id)],
            parent_commit=c_t3,
        )
        with self.assertRaisesRegex(V.VarsError, "relies references non-Cell"):
            self.repo.admit_and_advance("gov", c_cv6, expected_old=c_t3)

        # --- Stale ACCEPTANCE must propagate Stale to imported foreign witness & revoke Settled ---
        atoms_cv7: dict[bytes, bytes] = {}
        h_peer_pks = self._put_atom(atoms_cv7, V.atom_hvec([self.pk_peer]))
        h_peer_pol = self._put_atom(atoms_cv7, V.atom_pol1(1, h_peer_pks))
        s_peer = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("peerB/SCOPE")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("peerB")),
            slots=(h_peer_pol, h_peer_pol, V.H_LENS_KERNEL),
        )
        d_precond = V.Cell(
            h_schema=V.H_SCHEMA["decision"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("gov/dec.trust.peerB")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("Trust peerB auditors")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        q_local = V.Cell(
            h_schema=V.H_SCHEMA["question"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("gov/q.1")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("Is peerB theorem valid?")),
            slots=(V.H_SCHEMA["axiom"], h_peer_pol),
        )
        # Note: requires local question's evaluator policy pubkeys to be subset of local scope roster,
        # So let's use H_EMPTY (defaulting to local scope roster pk1) and have foreign_witness signed by pk1 in peerB
        h_peer_pks_pk1 = self._put_atom(atoms_cv7, V.atom_hvec([self.pk1]))
        h_peer_pol_pk1 = self._put_atom(atoms_cv7, V.atom_pol1(1, h_peer_pks_pk1))
        s_peer = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("peerB/SCOPE")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("peerB")),
            slots=(h_peer_pol_pk1, h_peer_pol_pk1, V.H_LENS_KERNEL),
        )
        q_local = V.Cell(
            h_schema=V.H_SCHEMA["question"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("gov/q.1")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("Is peerB theorem valid?")),
            slots=(V.H_SCHEMA["axiom"], V.H_EMPTY),
        )
        x_foreign_witness = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("peerB/witness.ax")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("Foreign proof answering q_local")),
            h_attests=self._put_atom(atoms_cv7, V.atom_hvec([q_local.id])),
        )
        acc_bridge = V.Cell(
            h_schema=V.H_SCHEMA["acceptance"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("gov/accept.witness")),
            h_payload=x_foreign_witness.id,
            h_relies=self._put_atom(atoms_cv7, V.atom_hvec([d_precond.id])),
            slots=(self._put_atom(atoms_cv7, V.atom_utf8("peerB")), s_peer.id),
        )
        c_cv7_1 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv7,
            [s_peer, d_precond, q_local, x_foreign_witness, acc_bridge],
            [
                V.Seal.sign(self.sk1, s_peer.id, s_peer.id),
                V.Seal.sign(self.sk1, d_precond.id, s_fork1.id),
                V.Seal.sign(self.sk1, q_local.id, s_fork1.id),
                V.Seal.sign(self.sk1, x_foreign_witness.id, s_peer.id),
                V.Seal.sign(self.sk1, acc_bridge.id, s_fork1.id),
            ],
            parent_commit=c_t3,
        )
        self.repo.admit_and_advance("gov", c_cv7_1, expected_old=c_t3)
        lens_cv7_1 = self.repo.lens("gov")
        self.assertTrue(lens_cv7_1["settled"][q_local.id], "q_local should initially be Settled via foreign witness")

        # Now retire d_precond -> acc_bridge becomes Stale -> x_foreign_witness becomes Stale -> q_local is NO LONGER Settled!
        atoms_cv7_2: dict[bytes, bytes] = {}
        ret_d = V.Cell(
            h_schema=V.H_SCHEMA["decision"],
            h_slot_name=self._put_atom(atoms_cv7_2, V.atom_utf8("gov/retire.trust")),
            h_payload=self._put_atom(atoms_cv7_2, V.atom_utf8("Revoke trust in peerB")),
            h_retires=self._put_atom(atoms_cv7_2, V.atom_hvec([d_precond.id])),
            h_loss=self._put_atom(atoms_cv7_2, V.atom_utf8("peerB audit lapsed")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        c_cv7_2 = self.repo.build_candidate_commit(
            "gov",
            atoms_cv7_2,
            [ret_d],
            [V.Seal.sign(self.sk1, ret_d.id, s_fork1.id)],
            parent_commit=c_cv7_1,
        )
        self.repo.admit_and_advance("gov", c_cv7_2, expected_old=c_cv7_1)
        lens_cv7_2 = self.repo.lens("gov")
        self.assertTrue(lens_cv7_2["stale"][acc_bridge.id], "ACCEPTANCE cell must be Stale after d_precond retired")
        self.assertTrue(lens_cv7_2["stale"][x_foreign_witness.id], "foreign witness must become Stale when ACCEPTANCE is Stale")
        self.assertFalse(lens_cv7_2["settled"][q_local.id], "q_local must lose Settled status when foreign witness becomes Stale")

    def test_05_signatures_names_dependencies_verdicts_acceptance(self) -> None:
        """Signature vectors, slot names, dependencies, replay ceiling, contradictory verdicts, acceptance boundaries."""
        # --- 1. Run all 34 Ed25519 vectors in `vectors/verify-sig.json` ---
        vectors_path = ROOT_DIR / "vectors" / "verify-sig.json"
        doc = json.loads(vectors_path.read_text(encoding="utf-8"))
        self.assertEqual(len(doc["vectors"]), 50)
        ed25519_vecs = [v for v in doc["vectors"] if "alg" not in v["input"]]
        self.assertEqual(len(ed25519_vecs), 34)
        for vec in ed25519_vecs:
            vid = vec["id"]
            inp = vec["input"]
            expected_valid = vec["expect"]["valid"]
            pk_raw = bytes.fromhex(inp["key"])
            sig_raw = bytes.fromhex(inp["sig"])
            msg = b"warrant-sig-v1:" + bytes.fromhex(inp["warrant_id"])
            actual = V.ed25519_verify(pk_raw, msg, sig_raw)
            self.assertEqual(actual, expected_valid, f"verify-sig vector {vid} ({vec.get('why')}) mismatch")

        # Also check RFC 8032 §7.1 Test 1 & Test 2 roundtrip
        rfc_sk1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        rfc_pk1 = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        rfc_sig1 = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        self.assertEqual(V.ed25519_pubkey(rfc_sk1), rfc_pk1)
        self.assertEqual(V.ed25519_sign(rfc_sk1, b""), rfc_sig1)
        self.assertTrue(V.ed25519_verify(rfc_pk1, b"", rfc_sig1))

        # Verify POL1 containing a weak public key is rejected
        weak_pk = bytes.fromhex("0100000000000000000000000000000000000000000000000000000000000000")
        self.assertTrue(V.weak_public_key(weak_pk))

        # Bootstrap scope `core` with 1-of-2 admission policy and 2-of-2 acceptance policy
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=2)

        # --- 2. Reserved `core/schema.*` namespace and unsafe slot names ---
        with self.assertRaisesRegex(V.VarsError, "slot name"):
            V.validate_slot_name("core/../escape")
        with self.assertRaisesRegex(V.VarsError, "slot name"):
            V.validate_slot_name("core/bad.lock/cell")

        atoms_cv9: dict[bytes, bytes] = {}
        fake_schema = V.Cell(
            h_schema=V.H_META_SCHEMA,
            h_slot_name=self._put_atom(atoms_cv9, V.atom_utf8("core/schema.forged")),
            h_payload=V.H_EMPTY,
            slots=(self._put_atom(atoms_cv9, V.atom_utf8("x:utf8")),),
        )
        c_cv9 = self.repo.build_candidate_commit(
            "core", atoms_cv9, [fake_schema], [V.Seal.sign(self.sk1, fake_schema.id, s0.id)], parent_commit=c0
        )
        with self.assertRaisesRegex(V.VarsError, "slot name 'core/schema.forged' is reserved"):
            self.repo.admit_and_advance("core", c_cv9, expected_old=c0)

        # --- 3. Duplicate unlinked local cells for the same `H_slot_name` must be rejected ---
        atoms_cv8: dict[bytes, bytes] = {}
        h_dup_slot = self._put_atom(atoms_cv8, V.atom_utf8("core/dup.axiom"))
        dup1 = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=h_dup_slot,
            h_payload=self._put_atom(atoms_cv8, V.atom_utf8("Claim A")),
        )
        dup2 = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=h_dup_slot,
            h_payload=self._put_atom(atoms_cv8, V.atom_utf8("Claim B")),
        )
        c_cv8 = self.repo.build_candidate_commit(
            "core",
            atoms_cv8,
            [dup1, dup2],
            [V.Seal.sign(self.sk1, dup1.id, s0.id), V.Seal.sign(self.sk1, dup2.id, s0.id)],
            parent_commit=c0,
        )
        with self.assertRaisesRegex(V.VarsError, "duplicate unlinked binding for slot"):
            self.repo.admit_and_advance("core", c_cv8, expected_old=c0)

        # --- 4. Contract without `schema.computation` in `H_relies` or Verdict without checkpoint in `H_relies` ---
        app_ik_bytes = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
        h_app_ik = V.sha256(app_ik_bytes)
        sr_env = SR.Environment([h_app_ik], {h_app_ik: app_ik_bytes})
        _, cid_hex = SR.root(h_app_ik, sr_env)
        comp_id = bytes.fromhex(cid_hex)

        atoms_cv7: dict[bytes, bytes] = {}
        self._put_atom(atoms_cv7, app_ik_bytes)
        h_env = self._put_atom(atoms_cv7, V.atom_environment([h_app_ik]))
        self._put_atom(atoms_cv7, V.atom_computation_root(h_app_ik, h_env))
        k_no_relies = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms_cv7, V.atom_utf8("core/contract.norelies")),
            h_payload=self._put_atom(atoms_cv7, V.atom_utf8("Missing H_relies to computation")),
            h_relies=V.H_EMPTY,
            slots=(V.H_PROVISIONAL, comp_id, V.H_K, V.H_EMPTY),
        )
        c_cv7_bad = self.repo.build_candidate_commit(
            "core", atoms_cv7, [k_no_relies], [V.Seal.sign(self.sk1, k_no_relies.id, s0.id)], parent_commit=c0
        )
        with self.assertRaisesRegex(V.VarsError, "contract/decision with non-empty required_comp"):
            self.repo.admit_and_advance("core", c_cv7_bad, expected_old=c0)

        # --- 5. Incremental checkpoint replay, gate ceiling (`NOT_ASSESSED`), and contradictory verdicts ---
        atoms_s22: dict[bytes, bytes] = {}
        self._put_atom(atoms_s22, app_ik_bytes)
        h_env = self._put_atom(atoms_s22, V.atom_environment([h_app_ik]))
        self._put_atom(atoms_s22, V.atom_computation_root(h_app_ik, h_env))
        comp_cell = V.Cell(
            h_schema=V.H_SCHEMA["computation"],
            h_slot_name=self._put_atom(atoms_s22, V.atom_utf8("core/comp.s22")),
            h_payload=comp_id,
        )
        h_rel_comp = self._put_atom(atoms_s22, V.atom_hvec([comp_cell.id]))
        k_s22 = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms_s22, V.atom_utf8("core/contract.s22")),
            h_payload=self._put_atom(atoms_s22, V.atom_utf8("APPLY(I,K) -> K")),
            h_relies=h_rel_comp,
            slots=(V.H_PROVISIONAL, comp_id, V.H_K, V.H_EMPTY),
        )
        ckpt0_doc, ckpt0_id, sb0 = SR.start(cid_hex, h_app_ik)
        res_nf = SR.advance(ckpt0_doc, ckpt0_id, sb0, sr_env, additional_credit=10)
        h_sb_nf = self._put_atom(atoms_s22, res_nf.state_bytes)
        ckpt_nf = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms_s22, V.atom_utf8("core/ckpt.s22")),
            h_payload=h_sb_nf,
            h_relies=h_rel_comp,
            slots=(
                comp_id,
                self._put_atom(atoms_s22, V.atom_u64(10)),
                self._put_atom(atoms_s22, V.atom_u64(res_nf.checkpoint["spent_total"])),
                self._put_atom(atoms_s22, V.atom_u64(res_nf.checkpoint["peak_semantic_size"])),
                self._put_atom(atoms_s22, V.atom_utf8("NORMAL_FORM")),
                self._put_atom(atoms_s22, V.atom_u64(res_nf.checkpoint["transition_claim"]["actions"])),
            ),
        )
        # Verify gate_mode=True with max_atp=1 (below delta_spent=4) returns "NOT_ASSESSED" instead of "INVALID"!
        status_ceiling = V.verify_checkpoint_replay(
            ckpt_nf,
            {**V.STD_SCHEMA_ATOMS, **atoms_s22},
            {comp_cell.id: comp_cell},
            max_atp=1,
            gate_mode=True,
        )
        self.assertEqual(status_ceiling, "NOT_ASSESSED")

        verdict_ok = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms_s22, V.atom_utf8("core/verdict.ok")),
            h_payload=k_s22.id,
            h_relies=self._put_atom(atoms_s22, V.atom_hvec([ckpt_nf.id])),
            h_attests=self._put_atom(atoms_s22, V.atom_hvec([k_s22.id])),
            slots=(
                ckpt_nf.id,
                V.H_REPLAYED,
                self._put_atom(atoms_s22, V.atom_utf8(SR.VERIFIER_ID)),
            ),
        )
        c_s22 = self.repo.build_candidate_commit(
            "core",
            atoms_s22,
            [comp_cell, k_s22, ckpt_nf, verdict_ok],
            [
                V.Seal.sign(self.sk1, comp_cell.id, s0.id),
                V.Seal.sign(self.sk1, k_s22.id, s0.id),
                V.Seal.sign(self.sk1, ckpt_nf.id, s0.id),
                V.Seal.sign(self.sk1, verdict_ok.id, s0.id),
            ],
            parent_commit=c0,
        )
        self.repo.admit_and_advance("core", c_s22, expected_old=c0)
        self.assertTrue(self.repo.lens("core")["settled"][k_s22.id])

        # Second evaluator sk2 publishes a contradictory `INVALID` verdict for `k_s22` under the same `verifier_id`: it
        # withdraws sk2's endorsement and no other key's, so sk1's, which meets the policy, still counts
        atoms_cv6_v: dict[bytes, bytes] = {}
        verdict_contradict = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms_cv6_v, V.atom_utf8("core/verdict.contradict")),
            h_payload=k_s22.id,
            h_relies=self._put_atom(atoms_cv6_v, V.atom_hvec([ckpt_nf.id])),
            h_attests=self._put_atom(atoms_cv6_v, V.atom_hvec([k_s22.id])),
            slots=(
                ckpt_nf.id,
                V.H_VERDICT_INVALID,
                self._put_atom(atoms_cv6_v, V.atom_utf8(SR.VERIFIER_ID)),
            ),
        )
        c_cv6_v = self.repo.build_candidate_commit(
            "core",
            atoms_cv6_v,
            [verdict_contradict],
            [V.Seal.sign(self.sk2, verdict_contradict.id, s0.id)],
            parent_commit=c_s22,
        )
        self.repo.admit_and_advance("core", c_cv6_v, expected_old=c_s22)
        lens_cv6_v = self.repo.lens("core")
        self.assertTrue(lens_cv6_v["settled"][k_s22.id], "another key's INVALID verdict withdraws nothing of sk1's")
        self.assertEqual(lens_cv6_v["invalidators"][k_s22.id], {self.pk2})
        # sk1 seals an INVALID verdict under that verifier id: its own endorsement goes
        atoms_cv6_w: dict[bytes, bytes] = {}
        verdict_own = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms_cv6_w, V.atom_utf8("core/verdict.own")),
            h_payload=k_s22.id,
            h_relies=self._put_atom(atoms_cv6_w, V.atom_hvec([ckpt_nf.id])),
            h_attests=self._put_atom(atoms_cv6_w, V.atom_hvec([k_s22.id])),
            slots=(
                ckpt_nf.id,
                V.H_VERDICT_INVALID,
                self._put_atom(atoms_cv6_w, V.atom_utf8(SR.VERIFIER_ID)),
            ),
        )
        c_cv6_v = self.repo.build_candidate_commit(
            "core",
            atoms_cv6_w,
            [verdict_own],
            [V.Seal.sign(self.sk1, verdict_own.id, s0.id)],
            parent_commit=c_cv6_v,
        )
        self.repo.admit_and_advance("core", c_cv6_v, expected_old=self.repo.ref_commit("core"))
        lens_cv6_v = self.repo.lens("core")
        self.assertFalse(lens_cv6_v["settled"][k_s22.id], "a key's own INVALID verdict withdraws its endorsement")
        self.assertTrue(lens_cv6_v["provisional"][k_s22.id])

        # --- 6. Pinned foreign scope, non-evictable 2-of-2 ACCEPTANCE, no cross-scope hereditary leak ---
        atoms_f: dict[bytes, bytes] = {}
        h_peer_pks = self._put_atom(atoms_f, V.atom_hvec([self.pk_peer]))
        h_peer_pol = self._put_atom(atoms_f, V.atom_pol1(1, h_peer_pks))
        s_peer_b = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_f, V.atom_utf8("peerB/SCOPE")),
            h_payload=self._put_atom(atoms_f, V.atom_utf8("peerB")),
            slots=(h_peer_pol, h_peer_pol, V.H_LENS_KERNEL),
        )
        s_peer_c = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms_f, V.atom_utf8("peerC/SCOPE")),
            h_payload=self._put_atom(atoms_f, V.atom_utf8("peerC")),
            slots=(h_peer_pol, h_peer_pol, V.H_LENS_KERNEL),
        )
        cell_c = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_f, V.atom_utf8("peerC/ax.c")),
            h_payload=self._put_atom(atoms_f, V.atom_utf8("Unaccepted claim from third scope peerC")),
        )
        cell_b = V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms_f, V.atom_utf8("peerB/ax.b")),
            h_payload=self._put_atom(atoms_f, V.atom_utf8("Claim from peerB relying on peerC")),
            h_relies=self._put_atom(atoms_f, V.atom_hvec([cell_c.id])),
        )
        acc_b = V.Cell(
            h_schema=V.H_SCHEMA["acceptance"],
            h_slot_name=self._put_atom(atoms_f, V.atom_utf8("core/accept.b")),
            h_payload=cell_b.id,
            slots=(self._put_atom(atoms_f, V.atom_utf8("peerB")), s_peer_b.id),
        )
        c_f1 = self.repo.build_candidate_commit(
            "core",
            atoms_f,
            [s_peer_b, s_peer_c, cell_c, cell_b, acc_b],
            [
                V.Seal.sign(self.sk_peer, s_peer_b.id, s_peer_b.id),
                V.Seal.sign(self.sk_peer, s_peer_c.id, s_peer_c.id),
                V.Seal.sign(self.sk_peer, cell_c.id, s_peer_c.id),
                V.Seal.sign(self.sk_peer, cell_b.id, s_peer_b.id),
                V.Seal.sign(self.sk1, acc_b.id, s0.id),
                V.Seal.sign(self.sk2, acc_b.id, s0.id),
            ],
            parent_commit=c_cv6_v,
        )
        self.repo.admit_and_advance("core", c_f1, expected_old=c_cv6_v)
        lens_f1 = self.repo.lens("core")
        self.assertTrue(lens_f1["accepted"][cell_b.id])
        self.assertFalse(
            lens_f1["accepted"][cell_c.id],
            "accepting peerB's cell_b must NOT hereditarily accept peerC's cell_c without a peerC ACCEPTANCE!",
        )
        self.assertTrue(
            lens_f1["stale"][cell_b.id],
            "cell_b must be Stale because its cross-scope dependency cell_c is not Active",
        )

        # Single co-signer `sk1` attempts to unilaterally retire 2-of-2 `acc_b` (when acc_threshold=2)
        atoms_cv12: dict[bytes, bytes] = {}
        retire_acc_b = V.Cell(
            h_schema=V.H_SCHEMA["decision"],
            h_slot_name=self._put_atom(atoms_cv12, V.atom_utf8("core/retire.acc.b")),
            h_payload=self._put_atom(atoms_cv12, V.atom_utf8("Unilateral attempt to retire 2-of-2 acceptance")),
            h_retires=self._put_atom(atoms_cv12, V.atom_hvec([acc_b.id])),
            h_loss=self._put_atom(atoms_cv12, V.atom_utf8("try evicting with 1 signature")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        c_cv12 = self.repo.build_candidate_commit(
            "core",
            atoms_cv12,
            [retire_acc_b],
            [V.Seal.sign(self.sk1, retire_acc_b.id, s0.id)],
            parent_commit=c_f1,
        )
        self.repo.admit_and_advance("core", c_cv12, expected_old=c_f1)
        lens_cv12 = self.repo.lens("core")
        self.assertFalse(
            lens_cv12["retired"][acc_b.id],
            "1-of-2 signer must NOT be able to unilaterally retire a 2-of-2 ACCEPTANCE cell!",
        )
        self.assertTrue(lens_cv12["active"][acc_b.id])


    # ------------------------------------------------------------------------------------------
    # Helpers for compact scenarios
    # ------------------------------------------------------------------------------------------
    def _admit(self, atoms: dict[bytes, bytes], cells: list, seals: list, parent: str) -> str:
        c = self.repo.build_candidate_commit("core", atoms, cells, seals, parent_commit=parent)
        self.repo.admit_and_advance("core", c, expected_old=parent)
        return c

    def _hv(self, atoms: dict[bytes, bytes], ids: list[bytes]) -> bytes:
        return self._put_atom(atoms, V.atom_hvec(ids))

    def _axiom(self, atoms: dict[bytes, bytes], name: str, text: str, **edges: list[bytes]) -> V.Cell:
        kw = {f"h_{k}": self._hv(atoms, v) for k, v in edges.items()}
        if "h_supersedes" in kw or "h_retires" in kw:
            kw["h_loss"] = self._put_atom(atoms, V.atom_utf8(f"loss: {name}"))
        return V.Cell(
            h_schema=V.H_SCHEMA["axiom"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
            h_payload=self._put_atom(atoms, V.atom_utf8(text)),
            **kw,
        )

    def test_06_stale_reaches_fixed_point_on_deep_acceptance_chain(self) -> None:
        """Pass 2 must iterate to the least fixed point, not a fixed 3 rounds.

        D <- A0 accepts X0;  X0 <- A1 accepts X1;  ...  X(n-2) <- A(n-1) accepts X(n-1).
        Each hop through an ACCEPTANCE costs one round; a 5-link chain needs 6.
        """
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms: dict[bytes, bytes] = {}
        h_peer_pol = self._put_atom(atoms, V.atom_pol1(1, self._hv(atoms, [self.pk_peer])))
        s_peer = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("peerB/SCOPE")),
            h_payload=self._put_atom(atoms, V.atom_utf8("peerB")),
            slots=(h_peer_pol, h_peer_pol, V.H_LENS_KERNEL),
        )
        d = self._axiom(atoms, "core/dep.d", "local dependency D")
        n = 5
        xs = [self._axiom(atoms, f"peerB/x{i}", f"foreign claim X{i}") for i in range(n)]
        accs = []
        for i in range(n):
            dep = d.id if i == 0 else xs[i - 1].id
            accs.append(
                V.Cell(
                    h_schema=V.H_SCHEMA["acceptance"],
                    h_slot_name=self._put_atom(atoms, V.atom_utf8(f"core/accept.x{i}")),
                    h_payload=xs[i].id,
                    h_relies=self._hv(atoms, [dep]),
                    slots=(self._put_atom(atoms, V.atom_utf8("peerB")), s_peer.id),
                )
            )
        seals = [V.Seal.sign(self.sk_peer, s_peer.id, s_peer.id), V.Seal.sign(self.sk1, d.id, s0.id)]
        seals += [V.Seal.sign(self.sk_peer, x.id, s_peer.id) for x in xs]
        seals += [V.Seal.sign(self.sk1, a.id, s0.id) for a in accs]
        c1 = self._admit(atoms, [s_peer, d, *xs, *accs], seals, c0)

        lens1 = self.repo.lens("core")
        for x in xs:
            self.assertTrue(lens1["active"][x.id] and not lens1["stale"][x.id] and lens1["settled"][x.id])

        atoms2: dict[bytes, bytes] = {}
        retire_d = self._axiom(atoms2, "core/retire.d", "withdraw D", retires=[d.id])
        self._admit(atoms2, [retire_d], [V.Seal.sign(self.sk1, retire_d.id, s0.id)], c1)

        lens2 = self.repo.lens("core")
        self.assertTrue(lens2["retired"][d.id])
        for i in range(n):
            self.assertTrue(lens2["stale"][accs[i].id], f"ACCEPTANCE A{i} must be Stale")
            self.assertTrue(lens2["stale"][xs[i].id], f"foreign X{i} must be Stale (its only acceptance is Stale)")
            self.assertFalse(lens2["settled"][xs[i].id], f"foreign X{i} must not stay Settled")

    def test_07_slot_rebinding_requires_authorized_supersedes_chain(self) -> None:
        """An unauthorized or unrelated eviction edge does not license a second binding of a name, and
        invalidating the middle of V3 -> V2 -> V1 must not resurrect V1 next to V3."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=2, acc_threshold=2)
        atoms1: dict[bytes, bytes] = {}
        v1 = self._axiom(atoms1, "core/value", "old")
        c1 = self._admit(atoms1, [v1], [V.Seal.sign(self.sk1, v1.id, s0.id)], c0)

        # (a) V2 rebinding, plus an unrelated R "invalidating" V1 with 1 of 2 required signatures
        atoms_a: dict[bytes, bytes] = {}
        v2_a = self._axiom(atoms_a, "core/value", "new")
        r = self._axiom(atoms_a, "core/unrelated", "rumour", invalidates=[v1.id])
        c_a = self.repo.build_candidate_commit(
            "core", atoms_a, [v2_a, r],
            [V.Seal.sign(self.sk1, v2_a.id, s0.id), V.Seal.sign(self.sk1, r.id, s0.id)],
            parent_commit=c1,
        )
        with self.assertRaisesRegex(V.VarsError, "duplicate unlinked binding|does not reach the prior binding"):
            self.repo.admit_and_advance("core", c_a, expected_old=c1)

        # (a2) A retires-only link is not a rebinding: retirement is not transitive, so it cannot keep a name unique
        atoms_a2: dict[bytes, bytes] = {}
        v2_a2 = self._axiom(atoms_a2, "core/value", "new-a2", retires=[v1.id])
        c_a2 = self.repo.build_candidate_commit(
            "core", atoms_a2, [v2_a2], [V.Seal.sign(self.sk1, v2_a2.id, s0.id)], parent_commit=c1
        )
        with self.assertRaisesRegex(V.VarsError, "does not reach the prior binding"):
            self.repo.admit_and_advance("core", c_a2, expected_old=c1)

        # (b) Pending rebinding: V2 supersedes V1 but only sk2 signs (not V1's author, no 2-of-2 quorum).
        #     Admitted, yet V2 stays inactive until the edge is authorized; V1 remains the one binding.
        atoms_b: dict[bytes, bytes] = {}
        v2 = self._axiom(atoms_b, "core/value", "new", supersedes=[v1.id])
        c2 = self._admit(atoms_b, [v2], [V.Seal.sign(self.sk2, v2.id, s0.id)], c1)
        lens2 = self.repo.lens("core")
        self.assertEqual([cid for cid in (v1.id, v2.id) if lens2["active"][cid]], [v1.id])

        # (c) V1's author co-signs V2 later: the supersedes edge latches and the rebinding completes
        c2b = self._admit({}, [], [V.Seal.sign(self.sk1, v2.id, s0.id)], c2)
        lens2b = self.repo.lens("core")
        self.assertTrue(lens2b["active"][v2.id])
        self.assertTrue(lens2b["superseded"][v1.id])

        # (d) : V3 supersedes V2 (chain, 2-of-2), then V2 is invalidated by a 2-of-2 counterexample
        atoms_d: dict[bytes, bytes] = {}
        v3 = self._axiom(atoms_d, "core/value", "newer", supersedes=[v2.id])
        c3 = self._admit(atoms_d, [v3], [V.Seal.sign(self.sk1, v3.id, s0.id), V.Seal.sign(self.sk2, v3.id, s0.id)], c2b)
        atoms_e: dict[bytes, bytes] = {}
        x = self._axiom(atoms_e, "core/counterexample.v2", "V2 was false", invalidates=[v2.id])
        self._admit(atoms_e, [x], [V.Seal.sign(self.sk1, x.id, s0.id), V.Seal.sign(self.sk2, x.id, s0.id)], c3)
        lens4 = self.repo.lens("core")
        self.assertTrue(lens4["invalidated"][v2.id])
        self.assertTrue(lens4["active"][v3.id])
        self.assertFalse(lens4["active"][v1.id], "V1 must not resurrect beside V3 when the middle V2 is invalidated")
        same_name_active = [cid for cid in (v1.id, v2.id, v3.id) if lens4["active"][cid]]
        self.assertEqual(same_name_active, [v3.id], "exactly one Active binding of core/value")

    def test_08_late_cosign_on_verdict_counts_and_grants_no_author_rights(self) -> None:
        """A detached SEAL added after a VERDICT's birth counts toward its witness quorum,
        exactly as late seals already count for ACCEPTANCE latches and eviction edges."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=2, acc_threshold=2)
        atoms1: dict[bytes, bytes] = {}
        k = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms1, V.atom_utf8("core/contract.k")),
            h_payload=self._put_atom(atoms1, V.atom_utf8("claim needing 2-of-2 attestation")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        w = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms1, V.atom_utf8("core/verdict.w")),
            h_payload=k.id,
            h_attests=self._hv(atoms1, [k.id]),
            slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(atoms1, V.atom_utf8(SR.VERIFIER_ID))),
        )
        c1 = self._admit(atoms1, [k, w], [V.Seal.sign(self.sk1, k.id, s0.id), V.Seal.sign(self.sk1, w.id, s0.id)], c0)
        self.assertTrue(self.repo.lens("core")["provisional"][k.id])

        c2 = self._admit({}, [], [V.Seal.sign(self.sk2, w.id, s0.id)], c1)
        lens2 = self.repo.lens("core")
        self.assertTrue(lens2["settled"][k.id], "late co-signature by sk2 must complete the 2-of-2 witness quorum")

        # Guard: the late co-signer is not an author of W, so it cannot retire W alone
        atoms3: dict[bytes, bytes] = {}
        r = self._axiom(atoms3, "core/retire.w", "sk2 tries to retire W alone", retires=[w.id])
        self._admit(atoms3, [r], [V.Seal.sign(self.sk2, r.id, s0.id)], c2)
        lens3 = self.repo.lens("core")
        self.assertFalse(lens3["retired"][w.id], "a late co-signer must not gain AuthorCanEvict rights")
        self.assertTrue(lens3["settled"][k.id])

    def test_09_unassessed_parent_cannot_root_a_replayed_child(self) -> None:
        """ReplayVerified(P1) => ReplayVerified(P0). A NOT_ASSESSED parent carrying a fabricated
        state must not become the trusted start of a REPLAYED child."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=2)
        atoms: dict[bytes, bytes] = {}
        # The task: input term I under an empty environment. Its true normal form is I itself.
        h_env = self._put_atom(atoms, V.atom_environment([]))
        comp_id = self._put_atom(atoms, V.atom_computation_root(V.H_I, h_env))
        # The lie: a terminal state whose term is K, made by swapping comp_id into an honest K state.
        app_ik = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
        h_app_ik = V.sha256(app_ik)
        env_ik = SR.Environment([h_app_ik], {h_app_ik: app_ik})
        _, cid_ik = SR.root(h_app_ik, env_ik)
        doc0, id0, sb0 = SR.start(cid_ik, h_app_ik)
        honest = SR.advance(doc0, id0, sb0, env_ik, additional_credit=10)
        fake_state = b"SGS1" + comp_id + honest.state_bytes[36:]
        self.assertEqual(V.sgs1_term_hash(fake_state)[1], V.H_K)
        h_fake = self._put_atom(atoms, fake_state)
        peak = self._put_atom(atoms, V.atom_u64(honest.checkpoint["peak_semantic_size"]))
        big = self._put_atom(atoms, V.atom_u64(10_000_001))  # one ATP above the verifier ceiling
        zero = self._put_atom(atoms, V.atom_u64(0))

        comp = V.Cell(
            h_schema=V.H_SCHEMA["computation"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/comp.fake")),
            h_payload=comp_id,
        )
        p0 = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/ckpt.p0")),
            h_payload=h_fake,
            h_relies=self._hv(atoms, [comp.id]),
            slots=(comp_id, big, big, peak, self._put_atom(atoms, V.atom_utf8("PAUSED")), zero),
        )
        p1 = V.Cell(
            h_schema=V.H_SCHEMA["checkpoint"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/ckpt.p1")),
            h_payload=h_fake,
            h_relies=self._hv(atoms, [comp.id, p0.id]),
            slots=(comp_id, big, big, peak, self._put_atom(atoms, V.atom_utf8("NORMAL_FORM")), zero),
        )
        k = V.Cell(
            h_schema=V.H_SCHEMA["contract"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/contract.fake")),
            h_payload=self._put_atom(atoms, V.atom_utf8("I reduces to K")),
            h_relies=self._hv(atoms, [comp.id]),
            slots=(V.H_PROVISIONAL, comp_id, V.H_K, V.H_EMPTY),
        )
        w = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/verdict.fake")),
            h_payload=k.id,
            h_relies=self._hv(atoms, [p1.id]),
            h_attests=self._hv(atoms, [k.id]),
            slots=(p1.id, V.H_REPLAYED, self._put_atom(atoms, V.atom_utf8(SR.VERIFIER_ID))),
        )
        cells = [comp, p0, p1, k, w]
        self._admit(atoms, cells, [V.Seal.sign(self.sk1, c.id, s0.id) for c in cells], c0)

        all_atoms = {**V.STD_SCHEMA_ATOMS, **atoms}
        all_cells = {c.id: c for c in cells}
        self.assertEqual(V.verify_checkpoint_replay(p0, all_atoms, all_cells, gate_mode=True), "NOT_ASSESSED")
        self.assertEqual(
            V.verify_checkpoint_replay(p1, all_atoms, all_cells, gate_mode=True),
            "NOT_ASSESSED",
            "a child replayed from a NOT_ASSESSED parent is itself NOT_ASSESSED",
        )
        with self.assertRaisesRegex(V.VarsError, "not replay-verified"):
            V.verify_checkpoint_replay(p1, all_atoms, all_cells, gate_mode=False)
        lens = self.repo.lens("core")
        self.assertFalse(lens["settled"][k.id], "Settled must not rest on a fabricated computation history")
        self.assertTrue(lens["provisional"][k.id])


    def test_10_scope_cells_use_the_reserved_scope_name(self) -> None:
        """Lean stage-1 finding: Rule 6 exempts scope cells, so a rotation could take the name of an Active
        binding and leave two Active cells with one H_slot_name. `<origin>/SCOPE` is now reserved both ways."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms1: dict[bytes, bytes] = {}
        v1 = self._axiom(atoms1, "core/value", "a binding")
        c1 = self._admit(atoms1, [v1], [V.Seal.sign(self.sk1, v1.id, s0.id)], c0)

        atoms2: dict[bytes, bytes] = {}
        h_pol = self._put_atom(atoms2, V.atom_pol1(1, self._hv(atoms2, [self.pk1, self.pk2])))
        s1 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms2, V.atom_utf8("core/value")),
            h_payload=self._put_atom(atoms2, V.atom_utf8("core")),
            h_supersedes=self._hv(atoms2, [s0.id]),
            h_loss=self._put_atom(atoms2, V.atom_utf8("rotation squatting core/value")),
            slots=(h_pol, h_pol, V.H_LENS_KERNEL),
        )
        c2 = self.repo.build_candidate_commit("core", atoms2, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "reserved scope name"):
            self.repo.admit_and_advance("core", c2, expected_old=c1)

        atoms3: dict[bytes, bytes] = {}
        squat = self._axiom(atoms3, "core/SCOPE", "a non-scope cell squatting the scope name")
        c3 = self.repo.build_candidate_commit("core", atoms3, [squat], [V.Seal.sign(self.sk1, squat.id, s0.id)], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "reserved scope name"):
            self.repo.admit_and_advance("core", c3, expected_old=c1)

    # ------------------------------------------------------------------------------------------
    # Rules decided by the kernel (§4.3): one scenario per fold refusal and per Pol_i row
    # ------------------------------------------------------------------------------------------
    def _genesis(self, adm: list[bytes], adm_thr: int, acc: list[bytes], acc_thr: int, signers: list[bytes],
                 scope: str = "core") -> tuple[str, V.Cell]:
        atoms = dict(V.STD_SCHEMA_ATOMS)
        s0 = V.Cell(
            h_schema=V.H_SCHEMA["scope"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8(f"{scope}/SCOPE")),
            h_payload=self._put_atom(atoms, V.atom_utf8(scope)),
            slots=(self._pol(atoms, adm_thr, adm), self._pol(atoms, acc_thr, acc), V.H_LENS_KERNEL),
        )
        c = self.repo.build_candidate_commit(scope, atoms, [*V.STD_SCHEMAS.values(), s0],
                                             [V.Seal.sign(sk, s0.id, s0.id) for sk in signers], parent_commit=None)
        self.repo.admit_and_advance(scope, c, expected_old=None)
        return c, s0

    def _pol(self, atoms: dict[bytes, bytes], thr: int, pks: list[bytes]) -> bytes:
        return self._put_atom(atoms, V.atom_pol1(thr, self._hv(atoms, sorted(pks))))

    def _refused(self, code: int, atoms: dict[bytes, bytes], cells: list, seals: list, parent: str) -> None:
        c = self.repo.build_candidate_commit("core", atoms, cells, seals, parent_commit=parent)
        with self.assertRaisesRegex(V.VarsError, rf"rules kernel E{code}:"):
            self.repo.admit_and_advance("core", c, expected_old=parent)

    def _scope_cell(self, atoms: dict[bytes, bytes], origin: str, payload: str, adm: tuple[int, list[bytes]],
                    **kw) -> V.Cell:
        pol = self._pol(atoms, *adm)
        return V.Cell(h_schema=V.H_SCHEMA["scope"], h_slot_name=self._put_atom(atoms, V.atom_utf8(f"{origin}/SCOPE")),
                      h_payload=self._put_atom(atoms, V.atom_utf8(payload)), slots=(pol, pol, V.H_LENS_KERNEL), **kw)

    def _contract(self, atoms: dict[bytes, bytes], name: str, tier: bytes, pol: bytes = V.H_EMPTY, **edges) -> V.Cell:
        kw = {f"h_{k}": self._hv(atoms, v) for k, v in edges.items()}
        if "h_supersedes" in kw:
            kw["h_loss"] = self._put_atom(atoms, V.atom_utf8(f"loss: {name}"))
        return V.Cell(h_schema=V.H_SCHEMA["contract"], h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
                      h_payload=self._put_atom(atoms, V.atom_utf8(f"statement {name}")),
                      slots=(tier, V.H_EMPTY, V.H_EMPTY, pol), **kw)

    def test_11_fold_refusals_are_decided_by_the_kernel(self) -> None:
        sk4 = b"\x04" * 32
        pk4 = V.ed25519_pubkey(sk4)
        # adm 1-of-{pk1}, acc 1-of-{pk2}: pk2 may seal only acceptance cells
        c0, s0 = self._genesis([self.pk1], 1, [self.pk2], 1, [self.sk1])

        a: dict[bytes, bytes] = {}
        ax = self._axiom(a, "core/ax", "sealed by an acceptance-only key")
        self._refused(-13, a, [ax], [V.Seal.sign(self.sk2, ax.id, s0.id)], c0)

        a = {}
        con = self._contract(a, "core/c", V.H_PROVISIONAL, self._pol(a, 1, [self.pk1, pk4]))
        self._refused(-16, a, [con], [V.Seal.sign(self.sk1, con.id, s0.id)], c0)

        # peerB: a self-sealed scope and one of its cells
        a = {}
        fb = self._scope_cell(a, "peerB", "peerB", (1, [self.pk_peer]))
        fx = self._axiom(a, "peerB/x", "a peerB fact")
        c1 = self._admit(a, [fb, fx], [V.Seal.sign(self.sk_peer, fb.id, fb.id), V.Seal.sign(self.sk_peer, fx.id, fb.id)], c0)
        self._refused(-14, {}, [], [V.Seal.sign(sk4, fx.id, s0.id)], c1)  # cross-seal by an outsider

        # peerC's scope needs 2-of-{peer, pk4} and carries one self-seal: its cells have no self-sealed scope
        a = {}
        fc = self._scope_cell(a, "peerC", "peerC", (2, [self.pk_peer, pk4]))
        fy = self._axiom(a, "peerC/y", "a peerC fact")
        self._refused(-17, a, [fc, fy], [V.Seal.sign(self.sk_peer, fc.id, fc.id), V.Seal.sign(self.sk_peer, fy.id, fc.id)], c1)

        # an acceptance pinned to a second, unsealed peerB scope
        a = {}
        fb2 = self._scope_cell(a, "peerB", "peerB#2", (1, [self.pk_peer]))
        acc = V.Cell(h_schema=V.H_SCHEMA["acceptance"], h_slot_name=self._put_atom(a, V.atom_utf8("core/acc")),
                     h_payload=fx.id, slots=(self._put_atom(a, V.atom_utf8("peerB")), fb2.id))
        self._refused(-21, a, [fb2, acc], [V.Seal.sign(self.sk2, acc.id, s0.id)], c1)

        # a rotation that also retires a cell
        a = {}
        rot = self._scope_cell(a, "core", "core#bad", (1, [self.pk1]), h_supersedes=self._hv(a, [s0.id]),
                               h_retires=self._hv(a, [fx.id]), h_loss=self._put_atom(a, V.atom_utf8("rotation")))
        self._refused(-19, a, [rot], [V.Seal.sign(self.sk1, rot.id, s0.id)], c1)

        # after a rotation, a seal under the old scope
        a = {}
        s1 = self._scope_cell(a, "core", "core#1", (1, [self.pk1]), h_supersedes=self._hv(a, [s0.id]),
                              h_loss=self._put_atom(a, V.atom_utf8("rotation")))
        c2 = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c1)
        a = {}
        ax = self._axiom(a, "core/late", "sealed under the superseded scope")
        self._refused(-12, a, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], c2)

    def test_12_quorum_refusals_at_genesis_and_rotation(self) -> None:
        atoms = dict(V.STD_SCHEMA_ATOMS)
        g = self._scope_cell(atoms, "gov", "gov", (2, [self.pk1, self.pk2]))
        c = self.repo.build_candidate_commit("gov", atoms, [*V.STD_SCHEMAS.values(), g],
                                             [V.Seal.sign(self.sk1, g.id, g.id)], parent_commit=None)
        with self.assertRaisesRegex(V.VarsError, r"rules kernel E-11:"):
            self.repo.admit_and_advance("gov", c, expected_old=None)

        c0, s0 = self._genesis([self.pk1, self.pk2], 2, [self.pk1, self.pk2], 1, [self.sk1, self.sk2])
        a: dict[bytes, bytes] = {}
        s1 = self._scope_cell(a, "core", "core#1", (1, [self.pk1]), h_supersedes=self._hv(a, [s0.id]),
                              h_loss=self._put_atom(a, V.atom_utf8("rotation")))
        self._refused(-20, a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)

    def test_13_governing_policy_rows(self) -> None:
        """Pol_i(v): a provisional contract or question is evicted under its evaluator policy; an owner contract only
        under the admission quorum, never by its author; an ATTESTED verdict never invalidates."""
        c0, s0 = self._genesis([self.pk1, self.pk2], 2, [self.pk1, self.pk2], 1, [self.sk1, self.sk2])
        a: dict[bytes, bytes] = {}
        pol2 = self._pol(a, 1, [self.pk2])
        v_con = self._contract(a, "core/c", V.H_PROVISIONAL, pol2)
        q_text = self._put_atom(a, V.atom_utf8("a question"))
        v_q = V.Cell(h_schema=V.H_SCHEMA["question"], h_slot_name=self._put_atom(a, V.atom_utf8("core/q")),
                     h_payload=q_text, slots=(V.H_SCHEMA["axiom"], pol2))
        v_own = self._contract(a, "core/o", V.H_OWNER)
        target = self._contract(a, "core/t", V.H_PROVISIONAL)
        c1 = self._admit(a, [v_con, v_q, v_own, target],
                         [V.Seal.sign(self.sk1, x.id, s0.id) for x in (v_con, v_q, v_own)]
                         + [V.Seal.sign(sk, target.id, s0.id) for sk in (self.sk1, self.sk2)], c0)

        a = {}
        w_con = self._contract(a, "core/c", V.H_PROVISIONAL, pol2, supersedes=[v_con.id])
        w_q = V.Cell(h_schema=V.H_SCHEMA["question"], h_slot_name=v_q.h_slot_name, h_payload=self._put_atom(a, V.atom_utf8("q2")),
                     slots=(V.H_SCHEMA["axiom"], pol2), h_supersedes=self._hv(a, [v_q.id]),
                     h_loss=self._put_atom(a, V.atom_utf8("loss: q")))
        w_own = self._contract(a, "core/o", V.H_OWNER, supersedes=[v_own.id])
        vid = self._put_atom(a, V.atom_utf8("a verifier"))
        attested = V.Cell(h_schema=V.H_SCHEMA["verdict"], h_slot_name=self._put_atom(a, V.atom_utf8("core/v")),
                          h_payload=target.id, slots=(V.H_EMPTY, V.H_ATTESTED, vid),
                          h_attests=self._hv(a, [target.id]), h_invalidates=self._hv(a, [target.id]))
        self._admit(a, [w_con, w_q, w_own, attested],
                    [V.Seal.sign(self.sk2, w_con.id, s0.id), V.Seal.sign(self.sk2, w_q.id, s0.id),
                     V.Seal.sign(self.sk1, w_own.id, s0.id)]
                    + [V.Seal.sign(sk, attested.id, s0.id) for sk in (self.sk1, self.sk2)], c1)
        lens = self.repo.lens("core")
        self.assertTrue(lens["superseded"][v_con.id] and lens["active"][w_con.id], "evaluator policy 1-of-{pk2} evicts")
        self.assertTrue(lens["superseded"][v_q.id] and lens["active"][w_q.id], "question evaluator policy evicts")
        self.assertFalse(lens["superseded"][v_own.id] or lens["active"][w_own.id], "owner tier: author alone cannot evict")
        self.assertTrue(lens["effective"][target.id], "an ATTESTED verdict's invalidates edge has no effect")


    def test_40_projection_is_recomputed_at_the_gate_and_settled_by_witnesses(self) -> None:
        """A projection Π = (tip, rules, input, state) is admitted only if the gate's own recomputation of the rules
        at `tip` gives the same input and state digests; it is Settled once its witness policy has signed it."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=2, acc_threshold=2)
        atoms1: dict[bytes, bytes] = {}
        ax = self._axiom(atoms1, "core/fact", "a fact")
        c1 = self._admit(atoms1, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], c0)

        h_in, h_state = self.repo.projection_digests("core", c1)
        self.assertEqual(len(h_in), 32)
        self.assertEqual(len(h_state), 32)

        def projection(atoms: dict[bytes, bytes], name: str, tip: str, state: bytes) -> V.Cell:
            return V.Cell(
                h_schema=V.H_SCHEMA["projection"],
                h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
                h_payload=V.H_EMPTY,
                slots=(
                    self._put_atom(atoms, V.atom_utf8(tip)),
                    V.H_LENS_KERNEL,
                    h_in,
                    state,
                    self._put_atom(atoms, V.atom_pol1(2, self._hv(atoms, [self.pk1, self.pk2]))),
                ),
            )

        # A false state digest is refused: the gate recomputes it
        atoms_bad: dict[bytes, bytes] = {}
        bad = projection(atoms_bad, "core/projection.bad", c1, bytes(32))
        c_bad = self.repo.build_candidate_commit("core", atoms_bad, [bad], [V.Seal.sign(self.sk1, bad.id, s0.id)], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "projection"):
            self.repo.admit_and_advance("core", c_bad, expected_old=c1)

        # A tip outside the chain is refused
        atoms_off: dict[bytes, bytes] = {}
        off = projection(atoms_off, "core/projection.off", "0" * 40, h_state)
        c_off = self.repo.build_candidate_commit("core", atoms_off, [off], [V.Seal.sign(self.sk1, off.id, s0.id)], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "projection"):
            self.repo.admit_and_advance("core", c_off, expected_old=c1)

        # The true projection is admitted; one witness of 2-of-2 leaves it Provisional, the second settles it
        atoms2: dict[bytes, bytes] = {}
        good = projection(atoms2, "core/projection.c1", c1, h_state)
        c2 = self._admit(atoms2, [good], [V.Seal.sign(self.sk1, good.id, s0.id)], c1)
        self.assertTrue(self.repo.lens("core")["provisional"][good.id])
        self._admit({}, [], [V.Seal.sign(self.sk2, good.id, s0.id)], c2)
        self.assertTrue(self.repo.lens("core")["settled"][good.id])


    def _projection(self, atoms: dict[bytes, bytes], name: str, tip: str, witnesses: list[bytes], thr: int,
                    **edges: list[bytes]) -> V.Cell:
        h_in, h_state = self.repo.projection_digests("core", tip)
        kw = {f"h_{k}": self._hv(atoms, v) for k, v in edges.items()}
        return V.Cell(
            h_schema=V.H_SCHEMA["projection"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
            h_payload=V.H_EMPTY,
            slots=(self._put_atom(atoms, V.atom_utf8(tip)), V.H_LENS_KERNEL, h_in, h_state,
                   self._put_atom(atoms, V.atom_pol1(thr, self._hv(atoms, witnesses)))),
            **kw,
        )

    def test_41_witness_outside_the_roster_signs_a_projection(self) -> None:
        """A projection's witnesses need not be in the scope's roster: a key of its witness_policy may seal that
        projection, and only that projection. Writing it still needs a roster seal."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms1: dict[bytes, bytes] = {}
        ax = self._axiom(atoms1, "core/fact", "a fact")
        c1 = self._admit(atoms1, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], c0)

        # Only the outside witness signs: refused, nobody in the roster wrote it
        atoms_w: dict[bytes, bytes] = {}
        lone = self._projection(atoms_w, "core/projection.lone", c1, [self.pk_peer], 1)
        c_lone = self.repo.build_candidate_commit("core", atoms_w, [lone], [V.Seal.sign(self.sk_peer, lone.id, s0.id)], parent_commit=c1)
        with self.assertRaises(V.VarsError):
            self.repo.admit_and_advance("core", c_lone, expected_old=c1)

        # A roster key writes it and the outside witness signs it: admitted and Settled by the witness alone
        atoms2: dict[bytes, bytes] = {}
        proj = self._projection(atoms2, "core/projection.c1", c1, [self.pk_peer], 1)
        c2 = self._admit(atoms2, [proj], [V.Seal.sign(self.sk1, proj.id, s0.id), V.Seal.sign(self.sk_peer, proj.id, s0.id)], c1)
        self.assertTrue(self.repo.lens("core")["settled"][proj.id])

        # The witness key has no other power: it cannot seal an ordinary local cell
        atoms3: dict[bytes, bytes] = {}
        other = self._axiom(atoms3, "core/other", "not a projection")
        c3 = self.repo.build_candidate_commit("core", atoms3, [other],
                                              [V.Seal.sign(self.sk1, other.id, s0.id), V.Seal.sign(self.sk_peer, other.id, s0.id)], parent_commit=c2)
        with self.assertRaises(V.VarsError):
            self.repo.admit_and_advance("core", c3, expected_old=c2)

    def test_42_projections_are_immutable_historical_facts(self) -> None:
        """A projection states the rules' result at an earlier commit and the gate has recomputed it, so nothing can
        evict it and it has no edges: its Settled status is exactly its witness quorum, which a client can check."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms1: dict[bytes, bytes] = {}
        ax = self._axiom(atoms1, "core/fact", "a fact")
        c1 = self._admit(atoms1, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], c0)
        atoms2: dict[bytes, bytes] = {}
        proj = self._projection(atoms2, "core/projection.c1", c1, [self.pk1], 1)
        c2 = self._admit(atoms2, [proj], [V.Seal.sign(self.sk1, proj.id, s0.id)], c1)
        self.assertTrue(self.repo.lens("core")["settled"][proj.id])

        for kind in ("invalidates", "retires"):
            atoms3: dict[bytes, bytes] = {}
            x = self._axiom(atoms3, f"core/evict.{kind}", "try to evict the projection", **{kind: [proj.id]})
            c3 = self.repo.build_candidate_commit("core", atoms3, [x], [V.Seal.sign(self.sk1, x.id, s0.id)], parent_commit=c2)
            with self.assertRaisesRegex(V.VarsError, "projection"):
                self.repo.admit_and_advance("core", c3, expected_old=c2)

        atoms4: dict[bytes, bytes] = {}
        with_edge = self._projection(atoms4, "core/projection.edge", c1, [self.pk1], 1, relies=[ax.id])
        c4 = self.repo.build_candidate_commit("core", atoms4, [with_edge], [V.Seal.sign(self.sk1, with_edge.id, s0.id)], parent_commit=c2)
        with self.assertRaisesRegex(V.VarsError, "projection"):
            self.repo.admit_and_advance("core", c4, expected_old=c2)


    def test_14_light_client_verifies_a_projection_bundle_without_the_repository(self) -> None:
        """A client holding only a projection bundle checks its witness seals, and, given the kernel's input and
        output bytes, checks them against the projection and reads the statuses by cell id."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms1: dict[bytes, bytes] = {}
        ax = self._axiom(atoms1, "core/fact", "a fact")
        c1 = self._admit(atoms1, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], c0)
        atoms2: dict[bytes, bytes] = {}
        proj = self._projection(atoms2, "core/projection.c1", c1, [self.pk1, self.pk_peer], 2)
        c2 = self._admit(atoms2, [proj], [V.Seal.sign(self.sk1, proj.id, s0.id)], c1)

        one = V.export_projection(self.repo, "core", proj.id)
        r1 = V.verify_projection(json.loads(json.dumps(one)))
        self.assertFalse(r1["witnessed"], "1 of 2 witnesses has signed")
        self.assertEqual(r1["tip"], c1)

        self._admit({}, [], [V.Seal.sign(self.sk_peer, proj.id, s0.id)], c2)
        bundle = json.loads(json.dumps(V.export_projection(self.repo, "core", proj.id)))
        r2 = V.verify_projection(bundle)
        self.assertTrue(r2["witnessed"])
        self.assertTrue(r2["data_ok"])
        self.assertTrue(r2["statuses"][ax.id.hex()]["active"], "the fact is Active at the projection's tip")
        self.assertEqual(r2["scope"], s0.id.hex())

        # Tampering is an error, never a quieter answer
        bad_out = dict(bundle, output=bundle["output"][:-2] + ("00" if bundle["output"][-2:] != "00" else "01"))
        with self.assertRaisesRegex(V.VarsError, "state"):
            V.verify_projection(bad_out)
        other = V.Seal.sign(self.sk_peer, ax.id, s0.id).encode().hex()
        with self.assertRaisesRegex(V.VarsError, "seal"):
            V.verify_projection(dict(bundle, seals=bundle["seals"] + [other]))

        # The same check from the command line, with no repository
        path = Path(self.tmp.name) / "bundle.json"
        path.write_text(json.dumps(bundle))
        out = subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), "inspect-projection", str(path)],
                             capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertTrue(json.loads(out.stdout)["witnessed"])


    def test_15b_chain_paths_from_a_worktree(self) -> None:
        """tools/minds_chain.py run from a linked worktree, whose `.git` is a file: the maintainer key, the members'
        keys, the pinned environments and the release checkouts all live in the common git directory's `vars`, the
        same as from the checkout itself (a release from a worktree raised NotADirectoryError, 2026-11-20)."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("minds_chain", ROOT_DIR / "tools" / "minds_chain.py")
        mc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mc)
        repo = Path(self.tmp.name) / "paths-main"
        wt = Path(self.tmp.name) / "paths-wt"
        q = dict(capture_output=True, check=True)
        subprocess.run(["git", "init", "-q", "-b", "main", str(repo)], **q)
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                        "--allow-empty", "-m", "root"], **q)
        subprocess.run(["git", "-C", str(repo), "worktree", "add", "-q", "--detach", str(wt)], **q)
        self.assertTrue((wt / ".git").is_file(), "a linked worktree's .git is a file")
        want = (repo / ".git" / "vars").resolve()
        self.assertEqual(mc.key_path(wt).resolve(), want / "maintainer.key", "a worktree reaches the checkout's key")
        self.assertEqual(mc.vars_dir(repo).resolve(), want)
        self.assertEqual(mc.vars_dir(wt).resolve(), want, "a worktree reaches the checkout's vars")
        want.mkdir(parents=True)
        sk = b"\x09" * 32
        (want / "member.key").write_text(sk.hex())
        pk = V.ed25519_pubkey(sk)
        self.assertEqual(mc.keys_on_this_host(wt, [pk]), [pk], "the members' keys are seen from a worktree")

    def test_15_minds_governs_itself(self) -> None:
        """tools/minds_chain.py on a scratch repository: genesis, two releases, each a Settled decision attested by
        the maintainer plus a witnessed projection of the chain that a client verifies from a bundle."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("minds_chain", ROOT_DIR / "tools" / "minds_chain.py")
        mc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mc)
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        c1, ids1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        c2, ids2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK", "lake build OK"])
        rows = {r["name"]: r for r in mc.show(self.repo_path)}
        self.assertTrue(rows["minds/release/aaaaaaaaaaaa"]["settled"])
        self.assertIn("main@" + "b" * 40, rows["minds/release/bbbbbbbbbbbb"]["statement"])
        self.assertTrue(all(r["settled"] for r in rows.values()))
        bundle = V.export_projection(V.GitVarsRepo(self.repo_path), "minds", ids2["projection"])
        r = V.verify_projection(json.loads(json.dumps(bundle)))
        self.assertTrue(r["witnessed"] and r["data_ok"])
        self.assertEqual(r["tip"], c1)
        self.assertTrue(r["statuses"][ids1["decision"].hex()]["active"])
        with self.assertRaises(V.VarsError):
            mc.init(self.repo_path, sk)


    def test_16_light_client_verifies_a_release_attestation(self) -> None:
        """A client holding only an attestation bundle recomputes Pass 3 for a decision: maintainer-attested, not
        contradicted, and — with a later projection — Active and not Stale at that projection's tip."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("minds_chain", ROOT_DIR / "tools" / "minds_chain.py")
        mc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mc)
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        c1, ids1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        c2, ids2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])  # its projection's tip is c1
        repo = V.GitVarsRepo(self.repo_path)

        bundle = json.loads(json.dumps(V.export_attestation(repo, "minds", ids1["decision"], ids2["projection"])))
        r = V.verify_attestation(bundle)
        self.assertTrue(r["attested"])
        self.assertIn("main@" + "a" * 40, r["statement"])
        self.assertEqual(r["authors"], [V.ed25519_pubkey(sk).hex()])
        self.assertEqual(r["tip"], c1)
        self.assertTrue(r["active_at_tip"])
        self.assertEqual(r["evidence"], "complete_at_tip")
        self.assertTrue(r["attested_at_tip"])
        self.assertTrue(r["accepted"])
        self.assertTrue(repo.lens("minds")["settled"][ids1["decision"]], "the bundle agrees with the full lens")

        # Without the maintainer's seal on the verdict there is no attestation; a stranger's seal does not count
        verdict_id = ids1["verdict"].hex()
        def seals_on(b, cid_hex):
            return [x for x in b["seals"] if V.Seal.decode(bytes.fromhex(x)).h_target.hex() == cid_hex]
        stripped = dict(bundle, seals=[x for x in bundle["seals"] if x not in seals_on(bundle, verdict_id)])
        self.assertFalse(V.verify_attestation(stripped)["attested"])
        scope_id = V.Cell.decode(bytes.fromhex(bundle["scope"])).id
        stranger = V.Seal.sign(b"\x09" * 32, ids1["verdict"], scope_id).encode().hex()
        self.assertFalse(V.verify_attestation(dict(stripped, seals=stripped["seals"] + [stranger]))["attested"])

        # A verdict about another cell, or a seal on an unrelated cell, is a refusal
        other = V.Cell.decode(bytes.fromhex(V.export_attestation(repo, "minds", ids2["decision"])["verdicts"][0]))
        with self.assertRaisesRegex(V.VarsError, "verdict"):
            V.verify_attestation(dict(bundle, verdicts=bundle["verdicts"] + [other.encode().hex()]))

        # A contradicting INVALID verdict by the maintainer, under the same verifier, withdraws the attestation
        atoms: dict[bytes, bytes] = {}
        d1 = ids1["decision"]
        bad = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/release/aaaaaaaaaaaa/contradicted")),
            h_payload=d1,
            h_attests=self._hv(atoms, [d1]),
            slots=(V.H_EMPTY, V.H_VERDICT_INVALID, self._put_atom(atoms, V.atom_utf8("minds-maintainer"))),
        )
        tip = repo.ref_commit("minds")
        c3 = repo.build_candidate_commit("minds", atoms, [bad], [V.Seal.sign(sk, bad.id, scope_id)], parent_commit=tip)
        repo.admit_and_advance("minds", c3, expected_old=tip)
        r3 = V.verify_attestation(json.loads(json.dumps(V.export_attestation(repo, "minds", d1))))
        self.assertFalse(r3["attested"], "a contradicting INVALID verdict blocks the attestation, as in Pass 3")

        path = Path(self.tmp.name) / "attestation.json"
        path.write_text(json.dumps(bundle))
        out = subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), "inspect-attestation", str(path)],
                             capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)

    def _minds_chain(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("minds_chain", ROOT_DIR / "tools" / "minds_chain.py")
        mc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mc)
        return mc

    def test_17_attestation_evidence_is_complete_at_the_projection_tip(self) -> None:
        """A supplier cannot hide a verdict or a seal the projection's tip holds; acceptance needs a witnessed
        projection; without one the result is only what the supplied evidence supports (Monday F34, F35)."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        _, ids1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        repo = V.GitVarsRepo(self.repo_path)
        d1 = ids1["decision"]
        scope_id = mc.governing_scope(repo)
        atoms: dict[bytes, bytes] = {}
        bad = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/release/aaaaaaaaaaaa/contradicted")),
            h_payload=d1,
            h_attests=self._hv(atoms, [d1]),
            slots=(V.H_EMPTY, V.H_VERDICT_INVALID, self._put_atom(atoms, V.atom_utf8("minds-maintainer"))),
        )
        tip = repo.ref_commit("minds")
        c_bad = repo.build_candidate_commit("minds", atoms, [bad], [V.Seal.sign(sk, bad.id, scope_id)], parent_commit=tip)
        repo.admit_and_advance("minds", c_bad, expected_old=tip)
        _, ids2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])  # its projection's tip holds `bad`

        bundle = json.loads(json.dumps(V.export_attestation(repo, "minds", d1, ids2["projection"])))
        r = V.verify_attestation(bundle)
        self.assertEqual((r["evidence"], r["attested"], r["attested_at_tip"], r["accepted"]),
                         ("complete_at_tip", False, False, False))

        # Hiding the INVALID verdict succeeds on supplied evidence alone — hence `evidence: supplied` — and is a
        # refusal once a projection holds the cell
        not_bad = lambda x: V.Seal.decode(bytes.fromhex(x)).h_target != bad.id
        hidden = dict(bundle, verdicts=[v for v in bundle["verdicts"] if v != bad.encode().hex()],
                      seals=[x for x in bundle["seals"] if not_bad(x)])
        alone = V.verify_attestation({k: v for k, v in hidden.items() if k != "projection"})
        self.assertEqual((alone["evidence"], alone["attested"], alone["accepted"]), ("supplied", True, False))
        with self.assertRaisesRegex(V.VarsError, "omits 1 verdict"):
            V.verify_attestation(hidden)

        # Hiding only the seals on it fools the supplied computation, not the tip's
        r = V.verify_attestation(dict(bundle, seals=[x for x in bundle["seals"] if not_bad(x)]))
        self.assertEqual((r["attested"], r["attested_at_tip"], r["accepted"]), (True, False, False))

        # An unwitnessed projection is not acceptance, and the CLI says so by its exit code
        _, ids3 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])
        good = json.loads(json.dumps(V.export_attestation(repo, "minds", ids2["decision"], ids3["projection"])))
        self.assertTrue(V.verify_attestation(good)["accepted"])
        unwitnessed = dict(good, projection=dict(good["projection"], seals=[]))
        r = V.verify_attestation(unwitnessed)
        self.assertEqual((r["attested_at_tip"], r["active_at_tip"], r["projection_witnessed"], r["accepted"]),
                         (True, True, False, False))
        for b, code in ((good, 0), (unwitnessed, 1), ({k: v for k, v in good.items() if k != "projection"}, 1)):
            path = Path(self.tmp.name) / "attestation.json"
            path.write_text(json.dumps(b))
            out = subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), "inspect-attestation", str(path)],
                                 capture_output=True, text=True)
            self.assertEqual(out.returncode, code, out.stdout + out.stderr)

    def test_18_release_refuses_unless_head_is_main_and_clean(self) -> None:
        """`release` records main@SHA only when the checks run on exactly that commit (Monday F33)."""
        mc = self._minds_chain()
        work = Path(self.tmp.name) / "work"
        work.mkdir()
        g = lambda *a: subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, check=True).stdout
        g("init", "-q", "-b", "main")
        g("commit", "-q", "--allow-empty", "-m", "one")
        self.assertEqual(mc.release_target(work), (g("rev-parse", "main").strip(), None))
        g("checkout", "-q", "-b", "other")
        g("commit", "-q", "--allow-empty", "-m", "two")
        self.assertIn("HEAD is not main", mc.release_target(work)[1] or "")
        g("checkout", "-q", "--detach", "main")
        self.assertIsNone(mc.release_target(work)[1], "a detached HEAD at main's commit is that commit")
        g("checkout", "-q", "main")
        (work / "x").write_text("x")
        self.assertIn("not clean", mc.release_target(work)[1] or "")

    def test_18b_release_publish_pushes_the_chain_then_dispatches_the_witness(self) -> None:
        """`release --publish` pushes refs/vars/heads/minds and then dispatches witness.yml (obligation 141bd684): in that
        order, and it stops, failing, at the first command that fails."""
        mc = self._minds_chain()
        calls = []
        def run(rc):
            def f(cmd, cwd=None):
                calls.append(cmd)
                return subprocess.CompletedProcess(cmd, rc.pop(0) if rc else 0)
            return f
        self.assertEqual(mc.publish(Path(self.tmp.name), run([0, 0])), 0)
        self.assertEqual(calls, [list(c) for c in mc.PUBLISH])
        self.assertEqual(calls[0][:2], ["git", "push"])
        self.assertEqual(calls[1][:3], ["gh", "workflow", "run"])
        calls.clear()
        self.assertEqual(mc.publish(Path(self.tmp.name), run([1])), 1)
        self.assertEqual(calls, [list(mc.PUBLISH[0])], "a failed push dispatches no witness")

    def test_18c_cover_seals_the_settled_release_so_a_reader_of_both_keys_accepts_it(self) -> None:
        """`cover`, the last step of `release --publish` (obligation ba1c174a): the witness settles a release and leaves its
        covering projection with one seal, so a reader who pins both keys refuses it. `cover` waits for that run, adds the
        maintainer's seal, pushes the chain and publishes the site; before the release settles it seals nothing, and it
        refuses a chain at origin that does not descend from this one."""
        import verify.minds_verify as MV
        mc = self._minds_chain()
        me = self.repo_path
        origin, bot = (Path(tempfile.mkdtemp(dir=me.parent)) for _ in range(2))
        for d in (origin, bot):
            self.addCleanup(shutil.rmtree, d, True)
        git = lambda path, *args: subprocess.run(["git", "-C", str(path), *args], capture_output=True, text=True, check=True).stdout.strip()
        chain = "refs/vars/heads/minds"
        mc.init(me, SK["m"])
        mc.join(me, SK["m"], PK["b"], "github-actions")
        _, rel = mc.release(me, SK["m"], self._commit_files({"claims.json": b'{"claims": []}\n'}, "m"), ["x OK"])
        for d, bare in ((origin, ["--bare"]), (bot, [])):
            subprocess.run(["git", "init", "-q", *bare, str(d)], check=True)
        for args in (("config", "user.name", "x"), ("config", "user.email", "x@x")):
            git(bot, *args)
        git(me, "remote", "add", "origin", str(origin))
        git(me, "push", "-q", "origin", chain)
        calls = []

        def run(cmd, **kw):
            if cmd[0] == "gh" or cmd[1] == "push":
                calls.append(cmd)
            return subprocess.CompletedProcess(cmd, 0) if cmd[0] == "gh" else subprocess.run(cmd, **{"capture_output": True, **kw})

        def witness_runs(_):
            git(bot, "fetch", "-q", str(origin), f"+{chain}:{chain}")
            mc.witness(bot, SK["b"], "github-actions", checks=lambda *a, **kw: (["x OK"], True))
            git(bot, "push", "-q", str(origin), chain)

        def accepted():
            repo = V.GitVarsRepo(me)
            doc = V.export_attestation(repo, "minds", rel["decision"], mc.covering_projection(repo, rel["decision"]))
            return MV.verify_attestation(doc, require=[PK["m"], PK["b"]])["accepted"]

        quiet = lambda: (contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()))
        before, naps = git(me, "rev-parse", chain), []
        with quiet()[0], quiet()[1]:
            self.assertEqual(mc.cover(me, SK["m"], run, naps.append, tries=3), 1, "the witness never ran")
        self.assertEqual((git(me, "rev-parse", chain), calls, len(naps)), (before, [], 2), "nothing sealed, pushed or published")

        with quiet()[0], quiet()[1]:
            self.assertEqual(mc.cover(me, SK["m"], run, witness_runs, tries=2), 0)
        self.assertEqual(calls, [list(c) for c in mc.COVERED])
        self.assertTrue(accepted(), "both seals are on the projection that covers the release")
        self.assertEqual(git(origin, "rev-parse", chain), git(me, "rev-parse", chain))
        tip = git(me, "rev-parse", chain)
        with quiet()[0], quiet()[1]:
            self.assertEqual(mc.cover(me, SK["m"], run, witness_runs), 0)
        self.assertEqual(git(me, "rev-parse", chain), tip, "run again, it seals nothing more")

        git(bot, "fetch", "-q", str(origin), f"+{chain}:{chain}")
        git(bot, "update-ref", chain, f"{tip}~1")
        mc.project(bot, SK["b"], force=True)  # a chain that forgot the maintainer's seal and went on
        git(bot, "push", "-q", "--force", str(origin), chain)
        calls.clear()
        with quiet()[0], quiet()[1], self.assertRaisesRegex(V.VarsError, "does not descend"):
            mc.cover(me, SK["m"], run, witness_runs)
        self.assertEqual((git(me, "rev-parse", chain), calls), (tip, []), "the local chain stays, and nothing is pushed")

    def test_19d_a_key_outside_the_roster_answers_as_an_overlay(self) -> None:
        """A key no member joined runs the same checks and writes its verdict as an overlay (4259a47d): sealed by that
        key, read beside the chain, counted for nothing. The chain does not move; the reader says whether the outside
        answer agrees with what the chain settled; a forged seal, a roster key, a seal on a cell the overlay lacks and a
        verdict on a decision the chain does not hold are refused."""
        mc = self._minds_chain()
        sk, out = b"\x07" * 32, b"\x09" * 32
        mc.init(self.repo_path, sk)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        repo = V.GitVarsRepo(self.repo_path)
        tip = repo.ref_commit("minds")
        good = lambda *a, **kw: (["test_vars1 OK"], True)
        bad = lambda *a, **kw: (["test_vars1 FAILED"], False)
        doc = json.loads(json.dumps(mc.verify_outside(self.repo_path, out, r1["decision"], "stranger", checks=good)))
        self.assertEqual(repo.ref_commit("minds"), tip, "an overlay moves no ref")
        try:
            got = mc.overlay(self.repo_path, doc)
        except V.VarsError as e:
            self.fail(f"the overlay verify_outside wrote is refused: {e}")
        self.assertEqual((got["key"], got["name"], got["outcome"], got["settled"], got["agrees"], got["checks"]),
                         (V.ed25519_pubkey(out).hex(), "stranger", "ATTESTED", True, True, 1))
        no = mc.overlay(self.repo_path, mc.verify_outside(self.repo_path, out, r1["decision"], "stranger", checks=bad))
        self.assertEqual((no["outcome"], no["agrees"]), ("INVALID", False), "a dissent reads as one, beside the chain")
        self.assertTrue(repo.lens("minds")["settled"][r1["decision"]], "and changes nothing the chain settled")
        forged = dict(doc, seals=[doc["seals"][0][:-2] + ("00" if doc["seals"][0][-2:] != "00" else "01")] + doc["seals"][1:])
        with self.assertRaisesRegex(V.VarsError, "malformed overlay"):
            mc.overlay(self.repo_path, forged)
        with self.assertRaisesRegex(V.VarsError, "seals each of its cells once"):
            mc.overlay(self.repo_path, dict(doc, seals=doc["seals"][1:]))
        elsewhere = [V.Seal.sign(out, V.Seal.decode(bytes.fromhex(x)).h_target, b"\x00" * 32).encode().hex() for x in doc["seals"]]
        with self.assertRaisesRegex(V.VarsError, "no scope of this chain"):
            mc.overlay(self.repo_path, dict(doc, seals=elsewhere))
        with self.assertRaisesRegex(V.VarsError, "on the roster"):
            mc.verify_outside(self.repo_path, sk, r1["decision"], "maintainer", checks=good)
        with self.assertRaisesRegex(V.VarsError, "one verdict, on a decision"):
            mc.overlay(self.repo_path, dict(doc, decision=r1["projection"].hex()))
        with self.assertRaisesRegex(V.VarsError, "not a minds.overlay@1"):
            mc.overlay(self.repo_path, dict(doc, format="minds.cells@1"))
        # documents its key did sign, each saying one thing an overlay may not
        cells = [V.Cell.decode(bytes.fromhex(x)) for x in doc["cells"]]
        scope, v = V.Seal.decode(bytes.fromhex(doc["seals"][0])).h_scope_ctx, cells[-1]

        def signed(cs, atoms=doc["atoms"], keys=(out,)):
            seals = [V.Seal.sign(keys[i % len(keys)], c.id, scope).encode().hex() for i, c in enumerate(cs)]
            return dict(doc, atoms=atoms, cells=[c.encode().hex() for c in cs], seals=seals)
        self.assertEqual(mc.overlay(self.repo_path, signed(cells)), got, "signed again as it was, it reads the same")
        for say, odd in (("not its hash", signed(cells, dict(doc["atoms"], **{"ab" * 32: "00"}))),
                         ("one key's", signed(cells, keys=(out, b"\x0a" * 32))),
                         ("missing or malformed", signed([*cells[:-1], dataclasses.replace(v, slots=(*v.slots[:2], b"\xee" * 32))])),
                         ("exactly the overlay's other cells", signed([v])),
                         ("ATTESTED or INVALID", signed([*cells[:-1], dataclasses.replace(v, slots=(v.slots[0], V.H_EMPTY, v.slots[2]))]))):
            with self.assertRaisesRegex(V.VarsError, say):
                mc.overlay(self.repo_path, odd)
        mc.join(self.repo_path, sk, V.ed25519_pubkey(out), "stranger")   # once a member, its answer belongs on the chain
        with self.assertRaisesRegex(V.VarsError, "on the roster"):
            mc.overlay(self.repo_path, doc)

    def test_19c_a_member_without_push_hands_its_verdict_over_as_a_bundle(self) -> None:
        """A member's verdict, recorded in its own clone, reaches the chain as a bundle anyone admits (9a0b88aa): the
        release settles; a bundle with one byte altered, a second ingest of the same bundle, and a bundle made after
        the chain moved on (a later release meanwhile) are answered by the gate, not by trust in the carrier."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])
        clone = Path(self.tmp.name) / "member-clone"
        shutil.copytree(self.repo_path, clone)
        fake = lambda *a, **kw: (["test_vars1 OK"], True)
        c, ok, _ = mc.verify_release(clone, sk2, r2["decision"], "second", checks=fake)
        self.assertTrue(ok)
        doc = json.loads(json.dumps(mc.bundle(clone, c)))
        self.assertIn(r2["decision"], [V.Cell.decode(bytes.fromhex(x)).h_payload for x in doc["cells"]],
                      "the bundle is what that commit added: the member's verdict on the release")
        repo = V.GitVarsRepo(self.repo_path)
        self.assertFalse(repo.lens("minds")["settled"][r2["decision"]])
        bad = dict(doc, seals=[doc["seals"][0][:-2] + ("00" if doc["seals"][0][-2:] != "00" else "01")] + doc["seals"][1:])
        with self.assertRaises(V.VarsError):
            mc.ingest(self.repo_path, bad)
        _, r3 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])     # the chain moves on meanwhile
        with self.assertRaisesRegex(V.VarsError, "not a minds.cells@1"):
            mc.ingest(self.repo_path, dict(doc, format="minds.cells@0"))
        mc.ingest(self.repo_path, doc)
        self.assertTrue(repo.lens("minds")["settled"][r2["decision"]], "the bundle settles the release it answers")
        with self.assertRaisesRegex(V.VarsError, "already"):
            mc.ingest(self.repo_path, doc)
        key = Path(self.tmp.name) / "new.key"
        pk = mc.keygen(key)
        self.assertEqual(V.ed25519_pubkey(bytes.fromhex(key.read_text().strip())), pk)
        self.assertEqual(oct(key.stat().st_mode & 0o777), "0o600")
        with self.assertRaisesRegex(V.VarsError, "never overwritten"):
            mc.keygen(key)

    def test_19_a_second_member_verifies_releases(self) -> None:
        """After `join`, a release is settled, and its projection witnessed, only when every member has attested and
        sealed: one key alone no longer suffices. A member's verdict follows the checks it ran itself."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        self.assertEqual(mc.roster(repo), sorted([V.ed25519_pubkey(sk), V.ed25519_pubkey(sk2)]))
        with self.assertRaisesRegex(V.VarsError, "already a member"):
            mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][r1["decision"]], "a release before the join stays settled")
        self.assertFalse(lens["settled"][r2["decision"]], "the maintainer alone no longer settles a release")
        self.assertFalse(lens["settled"][r2["projection"]], "nor witnesses a projection")
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertFalse(V.verify_attestation(b)["accepted"])

        seen = []
        def fake(repo_dir, sha, rules, ok=True, **kw):
            seen.append((sha, rules))
            return ["test_vars1 OK" if ok else "test_vars1 FAILED"], ok
        with self.assertRaisesRegex(V.VarsError, "not on the roster"):
            mc.verify_release(self.repo_path, b"\x09" * 32, r2["decision"], "stranger", checks=fake)
        _, ok, _ = mc.verify_release(self.repo_path, sk2, r2["decision"], "second", checks=fake)
        self.assertTrue(ok)
        self.assertEqual(seen, [("b" * 40, V.H_LENS_KERNEL)], "the checks ran on the commit the release names")
        with self.assertRaisesRegex(V.VarsError, "already recorded"):
            mc.verify_release(self.repo_path, sk2, r2["decision"], "second", checks=fake)
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][r2["decision"]])
        self.assertTrue(lens["settled"][r2["projection"]])
        self.assertEqual(mc.covering_projection(repo, r1["decision"]), r2["projection"])
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertTrue(V.verify_attestation(b)["accepted"])

        # The second member's failed checks leave the next release unsettled, however the maintainer votes
        _, r3 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])
        self.assertEqual(mc.covering_projection(repo, r1["decision"]), r2["projection"],
                         "a witnessed projection is preferred over a later unwitnessed one")
        _, ok, _ = mc.verify_release(self.repo_path, sk2, r3["decision"], "second",
                                     checks=lambda *a, **kw: fake(*a, ok=False))
        self.assertFalse(ok)
        lens = repo.lens("minds")
        self.assertFalse(lens["settled"][r3["decision"]])
        self.assertTrue(lens["settled"][r3["projection"]], "witnessing the chain does not depend on the checks")
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r2["decision"], r3["projection"])))
        r = V.verify_attestation(b)
        self.assertTrue(r["accepted"])
        self.assertEqual(len(r["endorsers_at_tip"]), 2)

    def test_20_checks_at_runs_in_a_fresh_checkout_at_the_released_commit(self) -> None:
        mc = self._minds_chain()
        work = Path(self.tmp.name) / "proj" / "minds"
        work.mkdir(parents=True)
        g = lambda *a: subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, check=True).stdout.strip()
        g("init", "-q", "-b", "main")
        (work / "f").write_text("one")
        g("add", "f")
        g("commit", "-q", "-m", "one")
        first = g("rev-parse", "HEAD")
        (work / "f").write_text("two")
        g("commit", "-q", "-am", "two")
        got = {}
        def spy(root, rules, python=None):
            got.update(head=subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True,
                                           text=True).stdout.strip(), f=(root / "f").read_text(), rules=rules,
                       sibling=(root.parent / "sigma-glyph").exists(), python=python)
            return ["spy OK"], True
        real, mc.run_checks = mc.run_checks, spy
        try:
            self.assertEqual(mc.checks_at(work, first, b"\x01" * 32), (["spy OK"], True))
        finally:
            mc.run_checks = real
        self.assertEqual(got, {"head": first, "f": "one", "rules": b"\x01" * 32, "sibling": False,
                               "python": sys.executable},
                         "nothing beside the worktree: the commit carries its dependencies (here none: this Python)")
        self.assertEqual(g("worktree", "list", "--porcelain").count("worktree "), 1, "the worktree is removed")
        self.assertEqual((work / "f").read_text(), "two", "the checkout itself is untouched")
        g("checkout", "-q", "-b", "side")
        g("commit", "-q", "--allow-empty", "-m", "side")
        side = g("rev-parse", "HEAD")
        g("checkout", "-q", "main")
        real, mc.run_checks = mc.run_checks, spy
        try:
            with self.assertRaises(subprocess.CalledProcessError, msg="a commit not on main is not a release"):
                mc.checks_at(work, side, V.H_LENS_KERNEL)
        finally:
            mc.run_checks = real

    def test_21_attestation_counts_what_the_lens_counts(self) -> None:
        """An INVALID verdict that judges the cell without attesting it still contradicts it in Pass 3, so a bundle
        must carry it; an INVALID verdict recorded after the projection's tip withdraws acceptance."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])
        d1 = r1["decision"]
        self.assertTrue(V.verify_attestation(V.export_attestation(repo, "minds", d1, r2["projection"]))["accepted"])

        atoms: dict[bytes, bytes] = {}
        bad = V.Cell(
            h_schema=V.H_SCHEMA["verdict"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/release/aaaaaaaaaaaa/withdrawn")),
            h_payload=d1,
            slots=(V.H_EMPTY, V.H_VERDICT_INVALID, self._put_atom(atoms, V.atom_utf8("minds-maintainer"))),
        )
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [bad], [V.Seal.sign(sk, bad.id, mc.governing_scope(repo))],
                                        parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)
        self.assertFalse(repo.lens("minds")["settled"][d1], "the lens: a non-attesting INVALID still contradicts")

        # After p2's tip: the supplied INVALID withdraws acceptance, though Pass 3 at the tip still settles
        r = V.verify_attestation(json.loads(json.dumps(V.export_attestation(repo, "minds", d1, r2["projection"]))))
        self.assertEqual((r["attested_at_tip"], r["contradicted_after_tip"], r["accepted"]), (True, True, False))

        # Within p3's tip: Pass 3 there agrees with the lens, and the bundle cannot leave the verdict out
        _, r3 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", d1, r3["projection"])))
        r = V.verify_attestation(b)
        self.assertEqual((r["evidence"], r["attested_at_tip"], r["accepted"]), ("complete_at_tip", False, False))
        hidden = dict(b, verdicts=[v for v in b["verdicts"] if v != bad.encode().hex()],
                      seals=[x for x in b["seals"] if V.Seal.decode(bytes.fromhex(x)).h_target != bad.id])
        with self.assertRaisesRegex(V.VarsError, "omits 1 verdict"):
            V.verify_attestation(hidden)

    def test_22_one_member_can_rotate_the_other_out_but_a_reader_pin_holds(self) -> None:
        """Monday F36: admission is 1-of-n, so one member alone may rotate the roster down to itself, after which its
        releases settle on the chain without the other. A reader who pins both keys still refuses them."""
        mc = self._minds_chain()
        ska, skb = b"\x07" * 32, b"\x08" * 32
        pka, pkb = V.ed25519_pubkey(ska), V.ed25519_pubkey(skb)
        mc.init(self.repo_path, ska)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, ska, pkb, "bob")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])  # bob never attests r1

        # Alice alone rotates Bob out: the gate admits it, as §3 check 1 asks only the admission quorum
        atoms: dict[bytes, bytes] = {}
        s = mc.governing_scope(repo)
        pol = self._pol(atoms, 1, [pka])
        solo = V.Cell(h_schema=V.H_SCHEMA["scope"], h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/SCOPE")),
                      h_payload=self._put_atom(atoms, V.atom_utf8("alice alone")),
                      h_supersedes=self._hv(atoms, [s]), h_loss=self._put_atom(atoms, V.atom_utf8("bob removed")),
                      slots=(pol, pol, V.H_LENS_KERNEL))
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [solo], [V.Seal.sign(ska, solo.id, s)], parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)
        self.assertEqual(mc.roster(repo), [pka])
        _, r2 = mc.release(self.repo_path, ska, "b" * 40, ["test_vars1 OK"])
        _, r3 = mc.release(self.repo_path, ska, "c" * 40, ["test_vars1 OK"])
        lens = repo.lens("minds")
        self.assertFalse(lens["settled"][r1["decision"]], "a release recorded under both still needs both")
        self.assertTrue(lens["settled"][r2["decision"]], "after the rotation Alice alone settles a release")

        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r2["decision"], r3["projection"])))
        self.assertTrue(V.verify_attestation(b)["accepted"], "the chain describes itself consistently")
        pinned = V.verify_attestation(b, require=[pka, pkb])
        self.assertFalse(pinned["accepted"], "a reader who pinned Bob's key does not accept it")
        self.assertEqual(pinned["required_missing"], [pkb.hex()])
        self.assertTrue(V.verify_attestation(b, require=[pka])["accepted"])

        # Bob rejoins and witnesses a later projection without having attested r2: still missing for the pin
        mc.join(self.repo_path, ska, pkb, "bob")
        _, r4 = mc.release(self.repo_path, ska, "d" * 40, ["test_vars1 OK"])
        mc.verify_release(self.repo_path, skb, r4["decision"], "bob", checks=lambda *a, **kw: (["test_vars1 OK"], True))
        b4 = json.loads(json.dumps(V.export_attestation(repo, "minds", r2["decision"], r4["projection"])))
        self.assertIn(pkb.hex(), V.verify_projection(b4["projection"])["witnesses"])
        self.assertEqual(V.verify_attestation(b4, require=[pka, pkb])["required_missing"], [pkb.hex()])

        path = Path(self.tmp.name) / "attestation.json"
        path.write_text(json.dumps(b))
        cli = lambda cmd, *a: subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), cmd, str(path), *a],
                                             capture_output=True, text=True).returncode
        self.assertEqual((cli("inspect-attestation"), cli("verify-attestation"),
                          cli("verify-attestation", "--require", pka.hex()),
                          cli("verify-attestation", "--require", pka.hex(), "--require", pkb.hex())), (0, 2, 0, 1))

    def test_23_a_member_revokes_its_own_attestation(self) -> None:
        """Monday F37: a member who attested a release and later finds a failure records INVALID under the same
        verifier id through `verify-release`, which contradicts its ATTESTED and unsettles the release."""
        mc = self._minds_chain()
        ska, skb = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, ska)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, ska, V.ed25519_pubkey(skb), "bob")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])
        ok_checks = lambda *a, **kw: (["test_vars1 OK"], True)
        bad_checks = lambda *a, **kw: (["test_vars1 FAILED"], False)
        mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=ok_checks)
        self.assertTrue(repo.lens("minds")["settled"][r1["decision"]])
        with self.assertRaisesRegex(V.VarsError, "already recorded"):
            mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=ok_checks)
        try:
            _, ok, _ = mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=bad_checks)
        except V.VarsError as e:
            self.fail(f"the member could not revoke its own attestation: {e}")
        self.assertFalse(ok)
        self.assertFalse(repo.lens("minds")["settled"][r1["decision"]], "Bob's INVALID withdraws Bob's ATTESTED")
        with self.assertRaisesRegex(V.VarsError, "already recorded"):
            mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=bad_checks)

    def test_24_releases_pin_the_sibling_checkouts(self) -> None:
        """Monday (F36 review, note): releases that pinned sigma-glyph and primitives commits are checked on those
        commits, extracted beside the worktree, not on whatever the sibling checkouts hold, and Book I is compared
        with the spec's pin. Releases since minds carries its dependencies pin nothing and see no siblings."""
        mc = self._minds_chain()
        proj = Path(self.tmp.name) / "proj"

        def repo(name):
            d = proj / name
            d.mkdir(parents=True)
            g = lambda *a: subprocess.run(["git", "-C", str(d), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                          capture_output=True, text=True, check=True).stdout.strip()
            g("init", "-q", "-b", "main")
            return d, g

        def commit(d, g, files, msg):
            for f, text in files.items():
                (d / f).parent.mkdir(parents=True, exist_ok=True)
                (d / f).write_text(text)
            g("add", "-A")
            g("commit", "-q", "-m", msg)
            return g("rev-parse", "HEAD")

        minds, gm = repo("minds")
        m1 = commit(minds, gm, {"f": "minds"}, "one")
        sg, gs = repo("sigma-glyph")
        pin = commit(sg, gs, {"impl/sigma_resume.py": "book one", "proofs/A.lean": "a", "README": "r1"}, "pin")
        s_same = commit(sg, gs, {"README": "r2"}, "docs only")
        s_new = commit(sg, gs, {"impl/sigma_resume.py": "book two"}, "book changed")
        pr, gp = repo("primitives")
        p1 = commit(pr, gp, {"v": "vectors one"}, "one")
        commit(pr, gp, {"v": "vectors two"}, "two")

        seen = {}
        def spy(root, rules, python=None):
            if not (root.parent / "sigma-glyph").exists():
                return ["spy OK"], True
            seen.update(book=(root.parent / "sigma-glyph" / "impl" / "sigma_resume.py").read_text(),
                        readme=(root.parent / "sigma-glyph" / "README").read_text(),
                        vectors=(root.parent / "primitives" / "v").read_text(),
                        linked=(root.parent / "sigma-glyph").is_symlink())
            return ["spy OK"], True
        real_checks, real_pin = mc.run_checks, mc.SIGMA_PIN
        mc.run_checks, mc.SIGMA_PIN = spy, pin
        try:
            lines, ok = mc.checks_at(minds, m1, V.H_LENS_KERNEL, {"sigma-glyph": s_same, "primitives": p1})
            self.assertTrue(ok, lines)
            self.assertEqual(seen, {"book": "book one", "readme": "r2", "vectors": "vectors one", "linked": False},
                             "the checks saw the pinned commits, not the checkouts")
            self.assertFalse((minds / ".git" / "vars" / "verify" / m1[:12] / "sigma-glyph").exists())
            lines, ok = mc.checks_at(minds, m1, V.H_LENS_KERNEL, {"sigma-glyph": s_new, "primitives": p1})
            self.assertFalse(ok)
            self.assertIn(f"sigma-glyph Book I equals the spec's pin {pin} FAILED", lines)
            self.assertEqual(mc.checks_at(minds, m1, V.H_LENS_KERNEL), (["spy OK"], True))
        finally:
            mc.run_checks, mc.SIGMA_PIN = real_checks, real_pin


        # The statement carries the pins, and verify-release hands them to the checks
        stmt = f"minds release main@{m1} rules@{V.H_LENS_KERNEL.hex()} sigma-glyph@{s_same} primitives@{p1}; checks: x"
        self.assertEqual(mc.parse_release(stmt), (m1, V.H_LENS_KERNEL, {"sigma-glyph": s_same, "primitives": p1}))
        self.assertEqual(mc.parse_release(f"minds release main@{m1} rules@{V.H_LENS_KERNEL.hex()}; checks: x"),
                         (m1, V.H_LENS_KERNEL, None))
        sk, skb = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, V.ed25519_pubkey(skb), "bob")
        _, r = mc.release(self.repo_path, sk, m1, ["x OK"], {"sigma-glyph": s_same, "primitives": p1})
        got = []
        mc.verify_release(self.repo_path, skb, r["decision"], "bob",
                          checks=lambda *a, **kw: (got.append((a[1:], kw)), (["x OK"], True))[1])
        then = V.GitVarsRepo(self.repo_path).commit_chain(V.GitVarsRepo(self.repo_path).ref_commit("minds"))[-2]
        self.assertEqual(got, [((m1, V.H_LENS_KERNEL), {"siblings": {"sigma-glyph": s_same, "primitives": p1},
                                                        "chain": then})])

    def test_25_readme_keys_are_the_chain_roster(self) -> None:
        """The member keys README.md publishes for pinning are the roster of this repository's own chain."""
        mc = self._minds_chain()
        repo = V.GitVarsRepo(ROOT_DIR)
        if repo.ref_commit(mc.SCOPE) is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":  # CI fetches the chain: a skip there would read as a pass
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            self.skipTest("refs/vars/heads/minds is not fetched in this clone")
        published = set(re.findall(r"\| `([0-9a-f]{64})` \|", (ROOT_DIR / "README.md").read_text()))
        self.assertEqual(published, {k.hex() for k in mc.roster(repo)})

    def test_26_concurrent_builders_get_their_own_cells(self) -> None:
        """Codex MND-01: two builders on one repository and scope, scheduled so that B stages between A's staging
        and A's write-tree; each candidate holds exactly its own cell (the schedule only orders real git calls)."""
        import threading
        old, scope, _ = self._bootstrap_genesis("core")
        staged_a, staged_b, read_a = threading.Event(), threading.Event(), threading.Event()
        original = V.subprocess.run

        def scheduled(cmd, *a, **kw):
            tag = threading.current_thread().name
            if tag == "A" and "write-tree" in cmd:
                staged_a.set()
                staged_b.wait(20)
                out = original(cmd, *a, **kw)
                read_a.set()
                return out
            if tag == "B" and "write-tree" in cmd:
                staged_b.set()
                read_a.wait(20)
            return original(cmd, *a, **kw)

        got, cells, errors = {}, {}, {}
        def worker(tag):
            try:
                build(tag)
            except Exception as e:  # noqa: BLE001 - reported below as a failed assertion
                errors[tag] = f"{type(e).__name__}: {e}"

        def build(tag):
            if tag == "B":
                staged_a.wait(20)
            atoms: dict[bytes, bytes] = {}
            cell = V.Cell(V.H_SCHEMA["axiom"], self._put_atom(atoms, V.atom_utf8("core/" + tag)),
                          self._put_atom(atoms, V.atom_utf8(tag)))
            cells[tag] = cell
            repo = V.GitVarsRepo(self.repo_path)
            c = repo.build_candidate_commit("core", atoms, [cell], [V.Seal.sign(self.sk1, cell.id, scope.id)],
                                            parent_commit=old)
            got[tag] = set(repo.read_cas_tree(c)[1])

        V.subprocess.run = scheduled
        try:
            ts = [threading.Thread(target=worker, args=(t,), name=t) for t in "AB"]
            for t in ts:
                t.start()
            for t in ts:
                t.join(60)
        finally:
            V.subprocess.run = original
        self.assertTrue(staged_b.is_set(), "the schedule interleaved the two builders")
        self.assertEqual(errors, {})
        for mine, other in (("A", "B"), ("B", "A")):
            self.assertIn(cells[mine].id, got[mine])
            self.assertNotIn(cells[other].id, got[mine])

    def test_27_a_historical_attestation_survives_a_rotation(self) -> None:
        """Codex MND-02: after `join`, exporting an older release with the projection that covers it bundles the
        scope that governed that projection's tip, so the bundle still verifies."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        before = V.export_attestation(repo, "minds", r1["decision"], r2["projection"])
        mc.join(self.repo_path, sk, V.ed25519_pubkey(b"\x08" * 32), "bob")
        after = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertEqual(after["scope"], before["scope"], "the scope of the projection's tip, not of the head")
        self.assertTrue(V.verify_attestation(after)["accepted"])

    def test_28_a_later_invalid_withdraws_only_its_own_verifier(self) -> None:
        """Codex MND-03: an INVALID recorded after the projection's tip withdraws the ATTESTED verdicts of its own
        verifier, as at the tip and in the lens; another verifier's INVALID does not."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        d1 = r1["decision"]

        def invalid(verifier, name):
            atoms: dict[bytes, bytes] = {}
            w = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(atoms, V.atom_utf8(name)), d1,
                       h_attests=self._hv(atoms, [d1]),
                       slots=(V.H_EMPTY, V.H_VERDICT_INVALID, self._put_atom(atoms, V.atom_utf8(verifier))))
            tip = repo.ref_commit("minds")
            c = repo.build_candidate_commit("minds", atoms, [w], [V.Seal.sign(sk, w.id, mc.governing_scope(repo))],
                                            parent_commit=tip)
            repo.admit_and_advance("minds", c, expected_old=tip)

        verify = lambda: V.verify_attestation(json.loads(json.dumps(
            V.export_attestation(repo, "minds", d1, r2["projection"]))))
        invalid("different-verifier", "minds/other-verifier")
        self.assertTrue(repo.lens("minds")["settled"][d1])
        r = verify()
        self.assertEqual((r["contradicted_after_tip"], r["accepted"]), (False, True))
        invalid("minds-maintainer", "minds/maintainer-withdraws")
        self.assertFalse(repo.lens("minds")["settled"][d1])
        r = verify()
        self.assertEqual((r["attested_at_tip"], r["contradicted_after_tip"], r["accepted"]), (True, True, False))

    def test_29_gate_enforces_payloads_and_enumerations(self) -> None:
        """Codex MND-04: each malformed cell is refused, and its well-formed neighbour admitted."""
        def attempt(build):
            T = TestVars1Conformance()
            T.setUp()
            try:
                c0, s0, _ = T._bootstrap_genesis("core")
                a: dict[bytes, bytes] = {}
                put = lambda raw: T._put_atom(a, raw)
                ax = V.Cell(V.H_SCHEMA["axiom"], put(V.atom_utf8("core/ax")), put(V.atom_utf8("axiom")))
                d = V.Cell(V.H_SCHEMA["decision"], put(V.atom_utf8("core/decision")), put(V.atom_utf8("statement")),
                           slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
                cells = build(put, ax, d, c0, s0, T)
                c = T.repo.build_candidate_commit("core", a, cells, [V.Seal.sign(T.sk1, x.id, s0.id) for x in cells],
                                                  parent_commit=c0)
                T.repo.admit_and_advance("core", c, expected_old=c0)
                return None
            except V.VarsError as e:
                return str(e)
            finally:
                T.tearDown()

        def verdict(put, d, code, ck=V.H_EMPTY, **kw):
            return V.Cell(V.H_SCHEMA["verdict"], put(V.atom_utf8("core/verdict")), d.id,
                          h_attests=put(V.atom_hvec([d.id])), slots=(ck, code, put(V.atom_utf8("verifier"))), **kw)

        def schema_cell(put, desc):
            sc = V.Cell(V.H_META_SCHEMA, put(V.atom_utf8("core/custom-schema")), V.H_EMPTY,
                        slots=(put(V.atom_utf8(desc)),))
            return [sc, V.Cell(sc.id, put(V.atom_utf8("core/custom")), put(V.atom_utf8("x")), slots=(V.H_ZERO,))]

        def projection(put, c0, s0, T, payload):
            hi, ho = T.repo.projection_digests("core", c0)
            return V.Cell(V.H_SCHEMA["projection"], put(V.atom_utf8("core/projection")), payload,
                          slots=(put(V.atom_utf8(c0)), V.H_LENS_KERNEL, hi, ho, s0.slots[0]))

        cases = {
            "statement payload": (
                lambda put, ax, d, *_: [ax, dataclasses.replace(d, h_payload=V.H_ZERO)],
                lambda put, ax, d, *_: [ax, d]),
            "computation payload": (
                lambda put, ax, d, *_: [ax, V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), V.H_ZERO)],
                None),
            "tier": (
                lambda put, ax, d, *_: [ax, dataclasses.replace(d, slots=(put(V.atom_utf8("owenr")), *d.slots[1:]))],
                lambda put, ax, d, *_: [ax, dataclasses.replace(d, slots=(V.H_PROVISIONAL, *d.slots[1:]))]),
            "loss": (
                lambda put, ax, d, *_: [ax, d, V.Cell(V.H_SCHEMA["axiom"], put(V.atom_utf8("core/retire")),
                                                      put(V.atom_utf8("retire")), h_retires=put(V.atom_hvec([ax.id])),
                                                      h_loss=put(V.atom_u64(123)))],
                lambda put, ax, d, *_: [ax, d, V.Cell(V.H_SCHEMA["axiom"], put(V.atom_utf8("core/retire")),
                                                      put(V.atom_utf8("retire")), h_retires=put(V.atom_hvec([ax.id])),
                                                      h_loss=put(V.atom_utf8("retired on purpose")))]),
            "field type": (
                lambda put, ax, d, *_: [ax, d, *schema_cell(put, "field:totally-unknown")],
                lambda put, ax, d, *_: [ax, d, *schema_cell(put, "field:u64")]),
            "field type, schema alone": (
                lambda put, ax, d, *_: [ax, d, schema_cell(put, "field:totally-unknown")[0]],
                lambda put, ax, d, *_: [ax, d, schema_cell(put, "field:u64")[0]]),
            "field descriptor shape": (
                lambda put, ax, d, *_: [ax, d, schema_cell(put, "no-type-here")[0]],
                None),
            "verdict code": (
                lambda put, ax, d, *_: [ax, d, verdict(put, d, put(V.atom_utf8("UNKNOWN")))],
                lambda put, ax, d, *_: [ax, d, verdict(put, d, V.H_VERDICT_INVALID)]),
            "attested with a witness": (
                lambda put, ax, d, *_: [ax, d, verdict(put, d, V.H_ATTESTED, ax.id, h_relies=put(V.atom_hvec([ax.id])))],
                lambda put, ax, d, *_: [ax, d, verdict(put, d, V.H_ATTESTED)]),
            "projection payload": (
                lambda put, ax, d, c0, s0, T: [ax, d, projection(put, c0, s0, T, V.H_ZERO)],
                lambda put, ax, d, c0, s0, T: [ax, d, projection(put, c0, s0, T, V.H_EMPTY)]),
        }
        for name, (bad, good) in cases.items():
            with self.subTest(name):
                self.assertIsNotNone(attempt(bad), f"{name}: the malformed cell was admitted")
                if good is not None:
                    self.assertIsNone(attempt(good), f"{name}: the well-formed neighbour was refused")

    def test_30_checkpoint_actions_are_replayed(self) -> None:
        """Codex MND-05: a checkpoint's `actions` must equal the replayed transition's action count."""
        def admit(actions):
            T = TestVars1Conformance()
            T.setUp()
            try:
                c0, s0, _ = T._bootstrap_genesis("core")
                a: dict[bytes, bytes] = {}
                put = lambda raw: T._put_atom(a, raw)
                raw = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
                h = put(raw)
                env = SR.Environment([h], {h: raw})
                cid = bytes.fromhex(SR.root(h, env)[1])
                self.assertEqual(put(V.atom_computation_root(h, put(V.atom_environment([h])))), cid)
                doc, i, state = SR.start(cid.hex(), h)
                nf = SR.advance(doc, i, state, env, 10)
                comp = V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), cid)
                ck = V.Cell(V.H_SCHEMA["checkpoint"], put(V.atom_utf8("core/ck")), put(nf.state_bytes),
                            h_relies=put(V.atom_hvec([comp.id])),
                            slots=(cid, put(V.atom_u64(10)), put(V.atom_u64(nf.checkpoint["spent_total"])),
                                   put(V.atom_u64(nf.checkpoint["peak_semantic_size"])), V.H_NORMAL_FORM,
                                   put(V.atom_u64(actions(nf.checkpoint["transition_claim"]["actions"])))))
                c = T.repo.build_candidate_commit("core", a, [comp, ck], [V.Seal.sign(T.sk1, x.id, s0.id)
                                                                          for x in (comp, ck)], parent_commit=c0)
                T.repo.admit_and_advance("core", c, expected_old=c0)
                return None
            except V.VarsError as e:
                return str(e)
            finally:
                T.tearDown()
        self.assertIsNone(admit(lambda n: n))
        self.assertIn("actions", admit(lambda n: n + 997) or "")
        self.assertIn("actions", admit(lambda n: 0) or "")

    def test_31_a_question_is_answered_by_any_cell_of_its_schema(self) -> None:
        """Codex MND-06: the INVALID-verdict exclusion is for contract and decision witnesses; a question whose
        expected schema is verdict is answered (Settled) by an INVALID verdict, as the spec now says."""
        old, scope, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        put = lambda raw: self._put_atom(a, raw)
        q = V.Cell(V.H_SCHEMA["question"], put(V.atom_utf8("core/q")), put(V.atom_utf8("Need a verdict")),
                   slots=(V.H_SCHEMA["verdict"], V.H_EMPTY))
        w = V.Cell(V.H_SCHEMA["verdict"], put(V.atom_utf8("core/no")), q.id, h_attests=put(V.atom_hvec([q.id])),
                   slots=(V.H_EMPTY, V.H_VERDICT_INVALID, put(V.atom_utf8("verifier"))))
        c = self.repo.build_candidate_commit("core", a, [q, w], [V.Seal.sign(self.sk1, x.id, scope.id) for x in (q, w)],
                                             parent_commit=old)
        self.repo.admit_and_advance("core", c, expected_old=old)
        self.assertTrue(self.repo.lens("core")["settled"][q.id])

    def _try_admit(self, build):
        """Admit `build(put, ax, d, c0, s0, T)` on a fresh `core` chain; None if admitted, else the refusal."""
        T = TestVars1Conformance()
        T.setUp()
        try:
            c0, s0, _ = T._bootstrap_genesis("core")
            a: dict[bytes, bytes] = {}
            put = lambda raw: T._put_atom(a, raw)
            ax = V.Cell(V.H_SCHEMA["axiom"], put(V.atom_utf8("core/ax")), put(V.atom_utf8("axiom")))
            d = V.Cell(V.H_SCHEMA["decision"], put(V.atom_utf8("core/d")), put(V.atom_utf8("decision")),
                       slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
            cells = build(put, ax, d, c0, s0, T)
            c = T.repo.build_candidate_commit("core", a, cells, [V.Seal.sign(T.sk1, x.id, s0.id) for x in cells],
                                              parent_commit=c0)
            T.repo.admit_and_advance("core", c, expected_old=c0)
            return None
        except V.VarsError as e:
            return str(e)
        finally:
            T.tearDown()

    def test_32_gate_validates_whole_objects(self) -> None:
        """Codex R2-01: roots, environments, nodes and states are validated whole, verdicts by the kinds they name,
        and a scope's payload is a UTF8 label; each case has its well-formed neighbour."""
        canon = lambda doc: json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()
        node = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)

        def comp(put, root_doc=None, env_doc=None):
            env = put(canon(env_doc) if env_doc is not None else V.atom_environment([]))
            rd = json.loads(V.atom_computation_root(V.H_I, env)) if root_doc is None else dict(root_doc, environment_id=env.hex())
            return V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), put(canon(rd)))

        def verdict(put, target, code, ck=V.H_EMPTY, **kw):
            return V.Cell(V.H_SCHEMA["verdict"], put(V.atom_utf8("core/verdict")), target.id,
                          slots=(ck, code, put(V.atom_utf8("verifier"))), **kw)

        def scope(put, s0, payload):
            return V.Cell(V.H_SCHEMA["scope"], put(V.atom_utf8("core/SCOPE")), payload,
                          h_supersedes=put(V.atom_hvec([s0.id])), h_loss=put(V.atom_utf8("rotate")), slots=s0.slots)

        def atom_only(raw):
            return lambda put, ax, d, *_: (put(raw), [ax])[1]

        cases = {
            "incomplete root": (
                lambda put, ax, d, *_: [ax, comp(put, root_doc={"schema": "sigma-resume.root@draft-1"})],
                lambda put, ax, d, *_: [ax, comp(put)]),
            "incomplete environment": (
                lambda put, ax, d, *_: [ax, comp(put, env_doc={"schema": "sigma-resume.environment@draft-1"})],
                lambda put, ax, d, *_: [ax, comp(put, env_doc={"schema": "sigma-resume.environment@draft-1",
                                                               "hashes": []})]),
            "REPLAYED naming an axiom": (
                lambda put, ax, d, *_: [ax, d, verdict(put, d, V.H_REPLAYED, ax.id, h_relies=put(V.atom_hvec([ax.id])),
                                                       h_attests=put(V.atom_hvec([d.id])))],
                None),
            "ATTESTED judging an axiom": (
                lambda put, ax, d, *_: [ax, verdict(put, ax, V.H_ATTESTED)],
                lambda put, ax, d, *_: [ax, verdict(put, ax, V.H_VERDICT_INVALID)]),
            "scope label not UTF8": (
                lambda put, ax, d, c0, s0, T: [scope(put, s0, put(V.atom_u64(55)))],
                lambda put, ax, d, c0, s0, T: [scope(put, s0, put(V.atom_utf8("rotated")))]),
            "node atom": (atom_only(b"\x00\x00" + b"x" * 32), atom_only(node)),
            "state atom": (atom_only(b"SGS1" + b"x" * 32 + b"X" + b"x" * 32),
                           atom_only(SR.start(V.sha256(b"c").hex(), V.sha256(node))[2])),
        }
        for name, (bad, good) in cases.items():
            with self.subTest(name):
                self.assertIsNotNone(self._try_admit(bad), f"{name}: the malformed object was admitted")
                if good is not None:
                    self.assertIsNone(self._try_admit(good), f"{name}: the well-formed neighbour was refused")

    def test_33_intrinsic_atoms_need_not_be_stored(self) -> None:
        """Codex R2-02: the same checkpoint, its u64 slots naming intrinsic H_ZERO, is admitted whether or not the
        zero atom is stored."""
        def build(store):
            def b(put, ax, d, c0, s0, T):
                raw = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
                h = put(raw)
                env = SR.Environment([h], {h: raw})
                root = put(V.atom_computation_root(h, put(V.atom_environment([h]))))
                doc, i, state = SR.start(root.hex(), h)
                honest = SR.advance(doc, i, state, env, 0)
                if store:
                    put(V.atom_u64(0))
                comp = V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), root)
                ck = V.Cell(V.H_SCHEMA["checkpoint"], put(V.atom_utf8("core/ck")), put(state),
                            h_relies=put(V.atom_hvec([comp.id])),
                            slots=(root, V.H_ZERO, V.H_ZERO, put(V.atom_u64(honest.checkpoint["peak_semantic_size"])),
                                   V.H_PAUSED, V.H_ZERO))
                ids.append(ck.id)
                return [comp, ck]
            return b
        ids: list = []
        self.assertEqual(V.sha256(V.atom_u64(0)), V.H_ZERO)
        self.assertIsNone(self._try_admit(build(False)), "intrinsic H_ZERO without its bytes stored")
        self.assertIsNone(self._try_admit(build(True)), "intrinsic H_ZERO with its bytes stored")
        self.assertEqual(ids[0], ids[1])

    def test_34_no_reference_to_a_later_born_cell(self) -> None:
        """Codex R2-03: an opaque digest equal to a future cell's id does not become a backward-in-time reference;
        that cell is refused, and any other cell is admitted."""
        old, scope, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        put = lambda raw: self._put_atom(a, raw)
        fa: dict[bytes, bytes] = {}
        future = V.Cell(V.H_SCHEMA["axiom"], self._put_atom(fa, V.atom_utf8("core/planned")),
                        self._put_atom(fa, V.atom_utf8("planned work")))
        schema = V.Cell(V.H_META_SCHEMA, put(V.atom_utf8("core/opaque-schema")), V.H_EMPTY,
                        slots=(put(V.atom_utf8("value:digest")),))
        holder = V.Cell(schema.id, put(V.atom_utf8("core/opaque")), put(V.atom_utf8("checksum")), slots=(future.id,))
        c1 = self.repo.build_candidate_commit("core", a, [schema, holder],
                                              [V.Seal.sign(self.sk1, x.id, scope.id) for x in (schema, holder)],
                                              parent_commit=old)
        self.repo.admit_and_advance("core", c1, expected_old=old)
        c2 = self.repo.build_candidate_commit("core", fa, [future], [V.Seal.sign(self.sk1, future.id, scope.id)],
                                              parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "later-born cell"):
            self.repo.admit_and_advance("core", c2, expected_old=c1)
        other = dataclasses.replace(future, h_payload=self._put_atom(fa, V.atom_utf8("other work")))
        c3 = self.repo.build_candidate_commit("core", fa, [other], [V.Seal.sign(self.sk1, other.id, scope.id)],
                                              parent_commit=c1)
        self.repo.admit_and_advance("core", c3, expected_old=c1)

    def test_35_parents_come_from_the_commit_header(self) -> None:
        """Codex R2-04: a `parent` line in the message is not a parent; a real second parent is still refused."""
        old, _, _ = self._bootstrap_genesis("core")
        tree = self.repo._git("rev-parse", old + "^{tree}").decode().strip()
        msg = self.repo._git("commit-tree", tree, "-p", old, "-m", "ordinary\n\nparent " + "f" * 40).decode().strip()
        try:
            self.repo.admit_and_advance("core", msg, expected_old=old)
        except V.VarsError as e:
            self.fail(f"a one-parent commit was refused for its message: {e}")
        tip = self.repo.ref_commit("core")
        merge = self.repo._git("commit-tree", tree, "-p", tip, "-p", old, "-m", "merge").decode().strip()
        with self.assertRaisesRegex(V.VarsError, "single parent"):
            self.repo.admit_and_advance("core", merge, expected_old=tip)

    def test_36_offline_verifier_in_a_fresh_folder(self) -> None:
        """Codex direction 2: verify/minds_verify.py alone, copied into a folder with no .git and no siblings and run
        with `python3 -I -S`, verifies real exported bundles and explains acceptance and refusal: counted witnesses
        and keys, blocked verifiers at and after the tip, the scope epoch, the policy, why a pinned key is missing,
        and an unsupported rules identity."""
        mc = self._minds_chain()
        ska, skb = b"\x07" * 32, b"\x08" * 32
        pka, pkb = V.ed25519_pubkey(ska), V.ed25519_pubkey(skb)
        mc.init(self.repo_path, ska)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, ska, "b" * 40, ["x OK"])
        scope1 = mc.governing_scope(repo)

        fresh_tmp = tempfile.TemporaryDirectory()
        self.addCleanup(fresh_tmp.cleanup)
        fresh = Path(fresh_tmp.name) / "client"
        fresh.mkdir()
        (fresh / "minds_verify.py").write_bytes((ROOT_DIR / "verify" / "minds_verify.py").read_bytes())
        self.assertEqual(sorted(p.name for p in fresh.iterdir()), ["minds_verify.py"])
        self.assertFalse(any((d / ".git").exists() for d in (fresh, *fresh.parents)), "no repository around it")
        self.assertFalse((fresh.parent / "sigma-glyph").exists() or (fresh.parent / "primitives").exists())
        env = {"PATH": "/usr/bin:/bin"}
        loaded = subprocess.run([sys.executable, "-I", "-S", "-c",
                                 "import sys; sys.path.insert(0, '.'); import minds_verify; "
                                 "print(sorted(m for m in sys.modules if m != '__main__' and m.split('.')[0] not in sys.stdlib_module_names))"],
                                cwd=fresh, env=env, capture_output=True, text=True)
        self.assertEqual(loaded.stdout.strip(), "['minds_verify']", loaded.stderr)

        def offline(cmd, bundle, *args):
            (fresh / "bundle.json").write_text(json.dumps(bundle))
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", cmd, "bundle.json", *args],
                                 cwd=fresh, env=env, capture_output=True, text=True)
            (fresh / "bundle.json").unlink()
            return out.returncode, (json.loads(out.stdout) if out.returncode in (0, 1) else out.stderr)

        # A real bundle verifies offline, and the trace names what was counted
        b1 = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        code, r = offline("inspect-attestation", b1)
        self.assertEqual((code, r["accepted_under_own_policy"], r["rules_status"]), (0, True, "known"))
        ex = r["explain"]
        self.assertEqual(ex["at_tip"]["counted"], [{"verdict": r1["verdict"].hex(), "verifier": "minds-maintainer",
                                                    "endorsers": [pka.hex()]}])
        self.assertEqual(ex["supplied"]["counted"], ex["at_tip"]["counted"])
        self.assertEqual((ex["at_tip"]["withdrawn"], ex["after_tip"]["withdrawn"]), ([], []))
        self.assertEqual(ex["scope_epoch"], scope1.hex())
        self.assertEqual((ex["policy"]["source"], ex["policy"]["threshold"], ex["policy"]["keys"]),
                         ("evaluator_policy", 1, [pka.hex()]))
        self.assertEqual(ex["rules"]["status"], "known")
        lib = V.verify_attestation(b1)
        lib["accepted_under_own_policy"] = lib.pop("accepted")  # inspect's own word (test 99)
        self.assertEqual(r, lib, "vars1.py and the standalone file are one implementation")
        code, p = offline("inspect-projection", b1["projection"])
        self.assertEqual((code, p["explain"]["scope_epoch"], p["explain"]["witnesses_missing"]), (0, scope1.hex(), []))
        self.assertEqual([(s["key"], s["counted"]) for s in p["explain"]["witness_seals"]], [(pka.hex(), True)])
        pcell = V.Cell.decode(bytes.fromhex(b1["projection"]["cell"]))
        ctx = V.Seal.decode(bytes.fromhex(b1["projection"]["seals"][0])).h_scope_ctx
        stranger = V.ed25519_pubkey(b"\x09" * 32)
        alien = V.Seal.sign(b"\x09" * 32, pcell.id, ctx).encode().hex()
        code, p = offline("inspect-projection", dict(b1["projection"], seals=[alien]))
        self.assertEqual((code, p["witnessed"], p["explain"]["witnesses_missing"]), (1, False, [pka.hex()]))
        self.assertEqual([(s["key"], s["counted"]) for s in p["explain"]["witness_seals"]], [(stranger.hex(), False)])

        # Mutated output bytes: refused
        out = b1["projection"]["output"]
        flipped = dict(b1, projection=dict(b1["projection"], output=out[:-2] + ("00" if out[-2:] != "00" else "01")))
        code, err = offline("inspect-attestation", flipped)
        self.assertEqual(code, 2)
        self.assertIn("state digest", err)

        # An unknown rules identity: witnessed and digest-consistent, yet never read as known
        other = dataclasses.replace(pcell, slots=(pcell.slots[0], V.sha256(b"other rules"), *pcell.slots[2:]))
        foreign = dict(b1["projection"], cell=other.encode().hex(), seals=[V.Seal.sign(ska, other.id, ctx).encode().hex()])
        code, p = offline("inspect-projection", foreign)
        self.assertEqual((code, p["witnessed"], p["data_ok"], p["rules_status"], p["statuses"], p["scope"]),
                         (1, True, True, "unsupported", None, None))
        self.assertIn("only the rules of KNOWN_RULES", p["explain"]["rules"]["reason"])
        code, r = offline("inspect-attestation", dict(b1, projection=foreign))
        self.assertEqual(code, 1, r)
        self.assertEqual((code, r["rules_status"], r["evidence"], r["attested_at_tip"], r["accepted_under_own_policy"]),
                         (1, "unsupported", "supplied", None, False))

        # A second member joins: the scope rotates; the earlier bundle keeps the epoch of its projection's tip
        mc.join(self.repo_path, ska, pkb, "bob")
        scope2 = mc.governing_scope(repo)
        self.assertNotEqual(scope1, scope2)
        _, r3 = mc.release(self.repo_path, ska, "c" * 40, ["x OK"])
        mc.verify_release(self.repo_path, skb, r3["decision"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        _, r4 = mc.release(self.repo_path, ska, "d" * 40, ["x OK"])
        mc.verify_release(self.repo_path, skb, r4["decision"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        b1 = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        code, r = offline("inspect-attestation", b1)
        self.assertEqual((code, r["explain"]["scope_epoch"]), (0, scope1.hex()))
        b3 = json.loads(json.dumps(V.export_attestation(repo, "minds", r3["decision"], r4["projection"])))
        code, r = offline("verify-attestation", b3, "--require", pka.hex(), "--require", pkb.hex())
        self.assertEqual((code, r["accepted"], r["explain"]["scope_epoch"]), (0, True, scope2.hex()))
        self.assertEqual(sorted((c["verifier"], c["endorsers"]) for c in r["explain"]["at_tip"]["counted"]),
                         [("bob", [pkb.hex()]), ("minds-maintainer", [pka.hex()])])
        self.assertEqual({c["verdict"] for c in r["explain"]["at_tip"]["counted"]},
                         {c.id.hex() for c in map(lambda h: V.Cell.decode(bytes.fromhex(h)), b3["verdicts"])})
        self.assertEqual((r["explain"]["policy"]["threshold"], r["explain"]["required"]),
                         (2, [{"key": pka.hex(), "reasons": []}, {"key": pkb.hex(), "reasons": []}]))
        # Substituting the rotated scope (with its atoms) into the earlier bundle: refused
        rotated = dict(b1, scope=b3["scope"], atoms=sorted(set(b1["atoms"]) | set(b3["atoms"])))
        code, err = offline("inspect-attestation", rotated)
        self.assertEqual(code, 2)
        self.assertIn("does not govern", err)

        # Bob withdraws after p4's tip: one of two witnesses gone, and a reader pinning Bob is told why
        mc.verify_release(self.repo_path, skb, r3["decision"], "bob", checks=lambda *a, **kw: (["x FAILED"], False))
        b3 = json.loads(json.dumps(V.export_attestation(repo, "minds", r3["decision"], r4["projection"])))
        code, r = offline("verify-attestation", b3, "--require", pka.hex(), "--require", pkb.hex(),
                          "--require", stranger.hex())
        self.assertEqual((code, r["attested_at_tip"], r["contradicted_after_tip"], r["accepted"]), (1, True, True, False))
        ex = r["explain"]
        self.assertEqual((ex["at_tip"]["withdrawn"], ex["after_tip"]["withdrawn"]), ([], [{"verifier": "bob", "key": pkb.hex()}]))
        self.assertEqual(ex["after_tip"]["withdrawn_endorsers"], [pkb.hex()])
        self.assertEqual([c["verifier"] for c in ex["after_tip"]["counted"]], ["minds-maintainer"])
        self.assertEqual(r["required_missing"], [pkb.hex(), stranger.hex()])
        self.assertEqual(ex["required"], [
            {"key": pka.hex(), "reasons": []},
            {"key": pkb.hex(), "reasons": ["its endorsement is withdrawn by an INVALID verdict after the tip"]},
            {"key": stranger.hex(), "reasons": ["does not endorse the cell at the projection's tip",
                                                "did not witness the projection"]},
        ])

        # Once a projection's tip holds Bob's INVALID it blocks there, and leaving it out is a refusal
        _, r5 = mc.release(self.repo_path, ska, "e" * 40, ["x OK"])
        mc.verify_release(self.repo_path, skb, r5["decision"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        b5 = json.loads(json.dumps(V.export_attestation(repo, "minds", r3["decision"], r5["projection"])))
        code, r = offline("inspect-attestation", b5)
        self.assertEqual((code, r["attested_at_tip"], r["explain"]["at_tip"]["withdrawn"]),
                         (1, False, [{"verifier": "bob", "key": pkb.hex()}]))
        self.assertEqual((r["explain"]["supplied"]["withdrawn"],
                          [c["verifier"] for c in r["explain"]["at_tip"]["counted"]]),
                         ([{"verifier": "bob", "key": pkb.hex()}], ["minds-maintainer"]))
        invalid = [v for v in b5["verdicts"] if V.Cell.decode(bytes.fromhex(v)).slots[1] == V.H_VERDICT_INVALID]
        self.assertEqual(len(invalid), 1)
        bad_id = V.Cell.decode(bytes.fromhex(invalid[0])).id
        hidden = dict(b5, verdicts=[v for v in b5["verdicts"] if v not in invalid],
                      seals=[x for x in b5["seals"] if V.Seal.decode(bytes.fromhex(x)).h_target != bad_id])
        code, err = offline("inspect-attestation", hidden)
        self.assertEqual(code, 2)
        self.assertIn("omits 1 verdict", err)

    def test_37_dependencies_are_pinned_by_content(self) -> None:
        """minds carries its dependencies: Book I from PyPI, checked by the modules' bytes at import (a modified
        sigma_resume first on the path is refused); the vendored Lean sources and vectors match their SOURCE."""
        for d in ("proofs/SigmaEval", "vectors"):
            listed = {}
            for line in (ROOT_DIR / d / "SOURCE").read_text().splitlines():
                parts = line.split()
                if len(parts) == 2 and len(parts[0]) == 64:
                    listed[parts[1]] = parts[0]
            self.assertTrue(listed, d)
            on_disk = {f.name for f in (ROOT_DIR / d).iterdir() if f.name != "SOURCE"}
            self.assertEqual(set(listed), on_disk, f"{d}: SOURCE lists exactly the files present")
            for name, digest in listed.items():
                self.assertEqual(V.sha256((ROOT_DIR / d / name).read_bytes()).hex(), digest, f"{d}/{name}")

        fake = Path(self.tmp.name) / "fake"
        fake.mkdir()
        (fake / "sigma_resume.py").write_bytes(Path(SR.__file__).read_bytes() + b"\n# modified\n")
        out = subprocess.run([sys.executable, "-c", "import vars1"], cwd=ROOT_DIR, capture_output=True, text=True,
                             env={**os.environ, "PYTHONPATH": str(fake)})
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("is not Book I", out.stderr)
        ok = subprocess.run([sys.executable, "-c", "import vars1"], cwd=ROOT_DIR, capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stderr)

    def _raw_commit(self, parent: str, entries: list[tuple[str, str]]) -> str:
        """A commit adding `(path, blob oid)` entries to `parent`'s tree, objects not checked (write-tree --missing-ok)."""
        env = {**os.environ, "GIT_INDEX_FILE": str(Path(self.tmp.name) / "raw-index")}
        git = lambda *a, inp=None: subprocess.run(["git", "-C", str(self.repo_path), *a], input=inp, env=env,
                                                  capture_output=True, check=True).stdout.decode().strip()
        git("read-tree", parent)
        git("update-index", "--add", "--index-info",
            inp="".join(f"100644 {oid}\t{path}\n" for path, oid in entries).encode())
        return git("commit-tree", git("write-tree", "--missing-ok"), "-p", parent, "-m", "raw")

    def _blob(self, raw: bytes) -> str:
        return subprocess.run(["git", "-C", str(self.repo_path), "hash-object", "-w", "--stdin"], input=raw,
                              capture_output=True, check=True).stdout.decode().strip()

    def test_38_caches_never_stand_in_for_new_bytes(self) -> None:
        """The host reads each commit once (its diff-tree delta) and keeps checked objects by content hash. New bytes
        are always read, hashed against their path and checked: a forged seal, bytes that do not hash to an
        already-checked object's name, and a missing object are refused by an instance whose caches hold the history;
        a missing object of an admitted commit is refused by a fresh instance. Caches change no result."""
        c0, s0, _ = self._bootstrap_genesis("core")
        repo = self.repo
        atoms: dict[bytes, bytes] = {}
        ax1 = self._axiom(atoms, "core/ax.1", "first")
        c1 = self._admit(atoms, [ax1], [V.Seal.sign(self.sk1, ax1.id, s0.id)], c0)

        # A forged seal: the same target, context and key as a valid one, one signature bit flipped
        atoms2: dict[bytes, bytes] = {}
        ax2 = self._axiom(atoms2, "core/ax.2", "second")
        good = V.Seal.sign(self.sk1, ax2.id, s0.id)
        forged = dataclasses.replace(good, signature=bytes([good.signature[0] ^ 1]) + good.signature[1:])
        cand = repo.build_candidate_commit("core", atoms2, [ax2], [forged], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "invalid or weak-key Ed25519 signature on SEAL"):
            repo.admit_and_advance("core", cand, expected_old=c1)

        # Bytes under the name of an object this instance has already checked (from a refused, unsealed candidate)
        cand = repo.build_candidate_commit("core", atoms2, [ax2], [], parent_commit=c1)
        with self.assertRaisesRegex(V.VarsError, "lacks a valid Seal"):
            repo.admit_and_advance("core", cand, expected_old=c1)
        self.assertIn(("cells", ax2.id), repo._checked)
        enc = ax2.encode()
        # (and, for a seal not yet checked, bytes that do not hash to its name)
        for kind, h, raw in (("cells", ax2.id, enc[:-1] + bytes([enc[-1] ^ 1])),
                             ("seals", good.id, good.encode()[:-1] + b"\x00")):
            path = f"cas/{kind}/{h.hex()[:2]}/{h.hex()[2:]}"
            cand = self._raw_commit(c1, [(path, self._blob(raw))])
            with self.assertRaisesRegex(V.VarsError, "CAS SHA-256 mismatch"):
                repo.admit_and_advance("core", cand, expected_old=c1)

        # A tree entry whose object is not in the store
        h = V.sha256(V.atom_utf8("never stored"))
        cand = self._raw_commit(c1, [(f"cas/atoms/{h.hex()[:2]}/{h.hex()[2:]}", "ab" * (len(c1) // 2))])
        with self.assertRaisesRegex(V.VarsError, "missing"):
            repo.admit_and_advance("core", cand, expected_old=c1)

        # After the refusals the valid commit is admitted, and a fresh instance computes the same fold and lens
        c2 = self._admit(atoms2, [ax2], [good], c1)
        warm = repo.lens("core")
        cold = V.GitVarsRepo(self.repo_path).lens("core")
        for name in ("active", "stale", "settled", "provisional"):
            self.assertEqual(warm[name], cold[name], name)
        self.assertEqual(warm["kernel_input"], cold["kernel_input"])
        self.assertTrue(cold["active"][ax2.id])

        # An admitted commit's object goes missing: a fresh instance (nothing cached) refuses the chain
        ls = subprocess.run(["git", "-C", str(self.repo_path), "ls-tree", "-r", c2], capture_output=True, text=True,
                            check=True).stdout
        oid = next(line.split()[2] for line in ls.splitlines() if line.endswith(ax1.id.hex()[2:]))
        (self.repo_path / ".git" / "objects" / oid[:2] / oid[2:]).unlink()
        with self.assertRaisesRegex(V.VarsError, "missing"):
            V.GitVarsRepo(self.repo_path).lens("core")

    def test_39_verify_needs_a_trust_anchor_the_reader_chose(self) -> None:
        """Monday F39: a bundle's own witness policy is self-declared. `verify-*` exits 0 only against keys the
        reader pins with --require (and, for a projection, with its data); `inspect-*` checks internal consistency
        and claims no trust."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        honest = json.loads(json.dumps(V.export_projection(repo, "minds", r2["projection"])))
        pk = V.ed25519_pubkey(sk).hex()

        # An attacker's projection: its own key as the whole witness policy, signed, no data
        ska = b"\x0b" * 32
        atoms: dict[bytes, bytes] = {}
        tip_atom = self._put_atom(atoms, V.atom_utf8("c" * 40))
        pol = self._pol(atoms, 1, [V.ed25519_pubkey(ska)])
        forged = V.Cell(V.H_SCHEMA["projection"], self._put_atom(atoms, V.atom_utf8("minds/projection/forged")),
                        V.H_EMPTY, slots=(tip_atom, V.H_LENS_KERNEL, V.sha256(b"in"), V.sha256(b"out"), pol))
        hv = V.parse_pol1(atoms[pol])[1]
        attack = {"format": honest["format"], "cell": forged.encode().hex(),
                  "atoms": [atoms[h].hex() for h in (tip_atom, pol, hv)],
                  "seals": [V.Seal.sign(ska, forged.id, forged.id).encode().hex()]}

        def cli(cmd, bundle, *pins):
            path = Path(self.tmp.name) / "bundle.json"
            path.write_text(json.dumps(bundle))
            args = [x for k in pins for x in ("--require", k)]
            return subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), cmd, str(path), *args],
                                  capture_output=True, text=True).returncode

        self.assertEqual(cli("inspect-projection", attack), 0, "internally consistent, and inspect claims no more")
        self.assertNotEqual(cli("verify-projection", attack), 0, "no trust anchor chosen by the reader")
        self.assertNotEqual(cli("verify-projection", attack, pk), 0, "the pinned key did not witness it")
        self.assertNotEqual(cli("verify-projection", attack, V.ed25519_pubkey(ska).hex()), 0, "no data to verify")
        self.assertEqual(cli("verify-projection", honest, pk), 0)
        self.assertNotEqual(cli("verify-projection", honest, V.ed25519_pubkey(ska).hex()), 0,
                            "data present, but the pinned key is not a witness")
        # A policy naming a pinned key that never sealed: in the policy is not the same as having witnessed
        hc = V.Cell.decode(bytes.fromhex(honest["cell"]))
        a2: dict[bytes, bytes] = {V.sha256(bytes.fromhex(x)): bytes.fromhex(x) for x in honest["atoms"]}
        pol2 = self._pol(a2, 1, [V.ed25519_pubkey(sk), V.ed25519_pubkey(ska)])
        two = dataclasses.replace(hc, slots=(*hc.slots[:4], pol2))
        both = dict(honest, cell=two.encode().hex(),
                    atoms=[a2[h].hex() for h in (hc.slots[0], pol2, V.parse_pol1(a2[pol2])[1])],
                    seals=[V.Seal.sign(sk, two.id, two.id).encode().hex()])
        self.assertEqual(cli("verify-projection", both, pk), 0)
        self.assertNotEqual(cli("verify-projection", both, V.ed25519_pubkey(ska).hex()), 0,
                            "named in the policy, but never sealed it")
        self.assertNotEqual(cli("verify-projection", {k: v for k, v in honest.items() if k not in ("input", "output")},
                                pk), 0, "a verified projection carries its data")

        att = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertEqual(cli("inspect-attestation", att), 0)
        self.assertNotEqual(cli("verify-attestation", att), 0, "the bundle's own scope policy is not a trust anchor")
        self.assertEqual(cli("verify-attestation", att, pk), 0)
        self.assertNotEqual(cli("verify-attestation", att, V.ed25519_pubkey(ska).hex()), 0)

    def test_43_test_numbers_are_unique(self) -> None:
        """Documents cite these tests by number (ASSURANCE.md), so a number names exactly one test."""
        numbers = re.findall(r"^    def test_(\d+)_", (ROOT_DIR / "test_vars1.py").read_text(), re.M)
        dupes = sorted({n for n in numbers if numbers.count(n) > 1})
        self.assertEqual(dupes, [], "test numbers used more than once")

    def test_44_supersedes_stays_within_a_schema_and_attested_names_no_witness(self) -> None:
        """Each rule alone, with its well-formed neighbour: a decision may not supersede an axiom (an axiom may); an
        ATTESTED verdict may not name even a real checkpoint (an INVALID verdict may)."""
        def supersede(schema_of_new):
            def b(put, ax, d, *_):
                newer = V.Cell(schema_of_new, put(V.atom_utf8("core/newer")), put(V.atom_utf8("newer")),
                               h_supersedes=put(V.atom_hvec([ax.id])), h_loss=put(V.atom_utf8("replaced")),
                               slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY) if schema_of_new == V.H_SCHEMA["decision"] else ())
                return [ax, newer]
            return b
        self.assertIn("cross-schema", self._try_admit(supersede(V.H_SCHEMA["decision"])) or "")
        self.assertIsNone(self._try_admit(supersede(V.H_SCHEMA["axiom"])))

        def verdict_naming_a_checkpoint(code):
            def b(put, ax, d, *_):
                raw = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
                h = put(raw)
                env = SR.Environment([h], {h: raw})
                root = put(V.atom_computation_root(h, put(V.atom_environment([h]))))
                doc, i, state = SR.start(root.hex(), h)
                nf = SR.advance(doc, i, state, env, 10)
                comp = V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), root)
                ck = V.Cell(V.H_SCHEMA["checkpoint"], put(V.atom_utf8("core/ck")), put(nf.state_bytes),
                            h_relies=put(V.atom_hvec([comp.id])),
                            slots=(root, put(V.atom_u64(10)), put(V.atom_u64(nf.checkpoint["spent_total"])),
                                   put(V.atom_u64(nf.checkpoint["peak_semantic_size"])), V.H_NORMAL_FORM,
                                   put(V.atom_u64(nf.checkpoint["transition_claim"]["actions"]))))
                w = V.Cell(V.H_SCHEMA["verdict"], put(V.atom_utf8("core/verdict")), d.id,
                           h_relies=put(V.atom_hvec([ck.id])), h_attests=put(V.atom_hvec([d.id])),
                           slots=(ck.id, code, put(V.atom_utf8("verifier"))))
                return [ax, d, comp, ck, w]
            return b
        self.assertIn("ATTESTED", self._try_admit(verdict_naming_a_checkpoint(V.H_ATTESTED)) or "")
        self.assertIsNone(self._try_admit(verdict_naming_a_checkpoint(V.H_VERDICT_INVALID)))

    def test_45_the_spec_is_a_projection_of_its_witnesses(self) -> None:
        """tools/check_claims.py passes on the repository, and refuses each way the spec could go green over nothing:
        an uncovered normative paragraph, an edited quote, a witness that does not exist, a tested claim without a
        mutant."""
        tool = ROOT_DIR / "tools" / "check_claims.py"
        spec = (ROOT_DIR / "VARS-1-SPEC.md").read_text()
        claims = json.loads((ROOT_DIR / "claims.json").read_text())

        assurance = (ROOT_DIR / "ASSURANCE.md").read_text()
        adoc = json.loads((ROOT_DIR / "assurance.json").read_text())
        norm = lambda t: re.sub(r"\s+", " ", t).strip()

        sdoc = json.loads((ROOT_DIR / "spec.json").read_text())

        def check(spec_text, claims_obj, assurance_text=assurance, assurance_doc=adoc, write=False, spec_doc=sdoc,
                  write_spec=False):
            d = Path(self.tmp.name)
            (d / "spec.md").write_text(spec_text)
            (d / "spec.json").write_text(json.dumps(spec_doc))
            (d / "claims.json").write_text(json.dumps(claims_obj))
            (d / "assurance.md").write_text(assurance_text)
            (d / "assurance.json").write_text(json.dumps(assurance_doc))
            out = subprocess.run([sys.executable, str(tool), "--spec", str(d / "spec.md"), "--spec-data", str(d / "spec.json"),
                                  "--claims", str(d / "claims.json"),
                                  "--assurance", str(d / "assurance.md"), "--assurance-data", str(d / "assurance.json"),
                                  *(["--write-assurance"] if write else []), *(["--write-spec"] if write_spec else [])],
                                 capture_output=True, text=True)
            return out.returncode, out.stdout

        code, out = check(spec, claims)
        self.assertEqual(code, 0, out)
        # VARS-1-SPEC.md is the rendering of spec.json: a hand edit is refused, whatever it says
        code, out = check(spec + "\nA new rule nobody holds to anything.\n", claims)
        self.assertEqual(code, 1)
        self.assertIn("VARS-1-SPEC.md is not the rendering of spec.json", out)
        # a mutant that loses only a named reason burns no claim about what is refused (Codex, G3 challenge)
        lent = json.loads(json.dumps(claims))
        next(c for c in lent["claims"] if c["id"] == "gate.no-crash")["mutants"].append("m-refs-seal")
        code, out = check(spec, lent)
        self.assertEqual(code, 1)
        self.assertIn("gate.no-crash: names m-refs-seal, a diagnostic mutant, but is not a claim about a reason", out)

        def parts(change):
            doc = json.loads(json.dumps(sdoc))
            change(doc["parts"])
            return doc

        at = next(i for i, x in enumerate(sdoc["parts"]) if x["text"] == "### 4.3 Rules object")
        # a block of §0–§5 that carries nothing; and the section is counted from the headings, never read from the part
        for extra in ({"kind": "block", "text": "A new rule nobody holds to anything."},
                      {"kind": "block", "section": 6, "text": "A new rule that says it lives in §6."}):
            code, out = check(spec, claims, spec_doc=parts(lambda ps: ps.insert(at + 1, extra)), write_spec=True)
            self.assertIn("carries no claim or informative passage", out, extra)
        # a carried quote must be in the carrier's own text
        canon = next(i for i, x in enumerate(sdoc["parts"]) if "atoms.canonical" in x.get("carries", []))
        edited = parts(lambda ps: ps[canon].__setitem__("text", ps[canon]["text"].replace("never normalized", "sometimes normalized")))
        code, out = check(spec, claims, spec_doc=edited, write_spec=True)
        self.assertIn(f"spec.json part {canon}: carries atoms.canonical, whose quote is not in its text", out)
        # a claim no part carries; and a "heading" that hides a paragraph
        code, out = check(spec, claims, write_spec=True,
                          spec_doc=parts(lambda ps: ps[canon].__setitem__("carries", [c for c in ps[canon]["carries"]
                                                                                    if c != "atoms.canonical"])))
        self.assertIn("atoms.canonical: carried by no part of spec.json", out)
        hidden = parts(lambda ps: ps.insert(at + 1, {"kind": "heading", "text": "## A rule\nnobody holds to anything."}))
        code, out = check(spec, claims, spec_doc=hidden, write_spec=True)
        self.assertIn("a heading is one heading line", out)
        weak = json.loads(json.dumps(claims))
        tested = next(c for c in weak["claims"] if c["status"] == "tested")
        tested["witnesses"] = ["test:test_99_does_not_exist"]
        code, out = check(spec, weak)
        self.assertIn("witness does not exist: test:test_99_does_not_exist", out)
        tested["witnesses"] = ["witness:test_99_does_not_exist"]  # the witness spike's tests, a kind of their own
        code, out = check(spec, weak)
        self.assertIn("witness does not exist: witness:test_99_does_not_exist", out)
        bare = json.loads(json.dumps(claims))
        tested = next(c for c in bare["claims"] if c["status"] == "tested")
        tested["mutants"] = []
        code, out = check(spec, bare)
        self.assertIn(f"{tested['id']}: tested without a mutant", out)
        # an unburned claim says why no mutant burns it, and only an unburned claim does; ASSURANCE.md's debt table is
        # the rendering of those reasons
        owed = json.loads(json.dumps(claims))
        debt = next(c for c in owed["claims"] if c["status"] == "tested" and "source" not in c)
        debt.update(status="unburned", reason="a reason this test gives it")
        del debt["mutants"]
        check(spec, owed, write=True)
        self.assertIn("a reason this test gives it", (Path(self.tmp.name) / "assurance.md").read_text(),
                      "the debt table renders every reason")
        del debt["reason"]
        code, out = check(spec, owed)
        self.assertIn(f"{debt['id']}: unburned without a reason", out)
        excused = json.loads(json.dumps(claims))
        tested = next(c for c in excused["claims"] if c["status"] == "tested")
        tested["reason"] = "a reason it does not need"
        code, out = check(spec, excused)
        self.assertIn(f"{tested['id']}: tested, yet it gives a reason for not being burned", out)
        # a claim on what the tools establish beyond the spec quotes ASSURANCE.md, and goes stale like any other
        moved = json.loads(json.dumps(claims))
        held = next(c for c in moved["claims"] if c.get("source") == "ASSURANCE.md")
        held["quote"] += " and more"
        code, out = check(spec, moved)
        self.assertIn(f"{held['id']}: quote in 0 rows of ASSURANCE.md", out)
        # ASSURANCE.md is the rendering of assurance.json and nothing else: no hand edit (a comment, a fence, a stray
        # row, raw HTML, where Codex review of PR #4 found nine ways to hide a quote in parsed Markdown) is accepted,
        # and rows are read from the data, so a withdrawn row's quote is held by nothing
        for edit in ("<!--\n" + "| x | Tested | — |" + "\n-->\n", "```\n| x | Tested | — |\n```\n", "\n| x | Tested | — |\n"):
            code, out = check(spec, claims, assurance + edit)
            self.assertEqual(code, 1, edit)
            self.assertIn("ASSURANCE.md is not the rendering of assurance.json", out)
        q = norm(held["quote"][: -len(" and more")])

        def with_row(change):
            doc = json.loads(json.dumps(adoc))
            for part in doc["parts"]:
                if "table" in part and part["table"]["header"][0] == "Claim":
                    for r in part["table"]["rows"]:
                        if q in norm(r[0]):
                            change(part["table"]["rows"], r)
                            return doc
            raise AssertionError("the claim's row is in the data")

        withdrawn = with_row(lambda rows, r: r.__setitem__(0, "`verify-release` does not check profiles"))
        code, out = check(spec, claims, assurance_doc=withdrawn, write=True)  # rendered, so only the data speaks
        self.assertIn(f"{held['id']}: quote in 0 rows of ASSURANCE.md", out)
        twice = with_row(lambda rows, r: rows.append(list(r)))
        code, out = check(spec, claims, assurance_doc=twice, write=True)
        self.assertIn(f"{held['id']}: quote in 2 rows of ASSURANCE.md", out)
        piped = with_row(lambda rows, r: r.__setitem__(1, "Not established | Tested, with mutants"))
        code, out = check(spec, claims, assurance_doc=piped, write=True)
        self.assertIn(f"{held['id']}: ASSURANCE.md row says 'Not established", out, "a | in a cell is cell text")
        self.assertIn("\\|", (Path(self.tmp.name) / "assurance.md").read_text(), "and rendered escaped")
        # a live row whose evidence cell no longer states the claim's status
        code, out = check(spec, claims, assurance_doc=with_row(lambda rows, r: r.__setitem__(1, "Assumed")), write=True)
        self.assertIn(f"{held['id']}: ASSURANCE.md row says 'Assumed'", out)
        # a claim over ASSURANCE.md that goes missing leaves its row vouching for itself: red, unless listed as debt
        gone = json.loads(json.dumps(claims))
        lost = next(c for c in gone["claims"] if c["id"] == "assurance.unheld-rows")
        gone["claims"].remove(lost)
        code, out = check(spec, gone)
        self.assertIn("ASSURANCE.md vouches for a row no claim holds", out)
        gone["unheld"].append(lost["quote"])
        code, out = check(spec, gone)
        self.assertNotIn("vouches for a row no claim holds", out)
        self.assertNotIn("`unheld` names", out)
        both = json.loads(json.dumps(claims))
        both["unheld"].append(lost["quote"])
        code, out = check(spec, both)
        self.assertEqual(code, 1)
        self.assertIn("a claim holds this row, and `unheld` still names it", out)
        for entry in ("a row nobody wrote", ""):
            stale = json.loads(json.dumps(claims))
            stale["unheld"].append(entry)
            code, out = check(spec, stale)
            self.assertEqual(code, 1, entry)
            self.assertRegex(out, r"`unheld` names \d+ vouching rows of ASSURANCE.md, not one: " + re.escape(repr(entry)))
        held["quote"], held["source"] = held["quote"][: -len(" and more")], "README.md"
        code, out = check(spec, moved)
        self.assertIn(f"{held['id']}: unknown source 'README.md'", out)

    def test_46_latches_and_witnesses_need_their_quorum_and_kind(self) -> None:
        """Below its quorum an acceptance admits nothing and a custom schema is not Authorized; at the quorum both
        are. A decision whose only verdict is NOT_ASSESSED is not Settled; an ATTESTED one settles it."""
        c0, s0 = self._genesis([self.pk1, self.pk2], 2, [self.pk1, self.pk2], 2, [self.sk1, self.sk2])
        a: dict[bytes, bytes] = {}
        fb = self._scope_cell(a, "peerB", "peerB", (1, [self.pk_peer]))
        fx = self._axiom(a, "peerB/x", "a peerB fact")
        schema = V.Cell(V.H_META_SCHEMA, self._put_atom(a, V.atom_utf8("core/custom")), V.H_EMPTY,
                        slots=(self._put_atom(a, V.atom_utf8("n:u64")),))
        acc = V.Cell(h_schema=V.H_SCHEMA["acceptance"], h_slot_name=self._put_atom(a, V.atom_utf8("core/acc")),
                     h_payload=fx.id, slots=(self._put_atom(a, V.atom_utf8("peerB")), fb.id))
        d = V.Cell(V.H_SCHEMA["decision"], self._put_atom(a, V.atom_utf8("core/d")), self._put_atom(a, V.atom_utf8("d")),
                   slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
        na = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8("core/na")), d.id,
                    h_attests=self._hv(a, [d.id]),
                    slots=(V.H_EMPTY, V.H_NOT_ASSESSED, self._put_atom(a, V.atom_utf8("v1"))))
        c1 = self._admit(a, [fb, fx, schema, acc, d, na],
                         [V.Seal.sign(self.sk_peer, fb.id, fb.id), V.Seal.sign(self.sk_peer, fx.id, fb.id),
                          V.Seal.sign(self.sk1, schema.id, s0.id), V.Seal.sign(self.sk1, acc.id, s0.id),
                          V.Seal.sign(self.sk1, d.id, s0.id), V.Seal.sign(self.sk1, na.id, s0.id),
                          V.Seal.sign(self.sk2, na.id, s0.id)], c0)
        lens = self.repo.lens("core")
        self.assertFalse(lens["accepted"][fx.id], "an acceptance below its quorum admits nothing")
        self.assertFalse(lens["settled"][schema.id], "a custom schema below the admission quorum is not Authorized")
        self.assertFalse(lens["settled"][d.id], "a NOT_ASSESSED verdict is no witness")

        a = {}
        ok = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8("core/ok")), d.id,
                    h_attests=self._hv(a, [d.id]), slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(a, V.atom_utf8("v2"))))
        self._admit(a, [ok], [V.Seal.sign(self.sk2, schema.id, s0.id), V.Seal.sign(self.sk2, acc.id, s0.id),
                              V.Seal.sign(self.sk1, ok.id, s0.id), V.Seal.sign(self.sk2, ok.id, s0.id)], c1)
        lens = self.repo.lens("core")
        self.assertTrue(lens["accepted"][fx.id])
        self.assertTrue(lens["settled"][schema.id])
        self.assertTrue(lens["settled"][d.id])

    # -- rules v2 (RULES-V2.md, dormant) and changing the rules (VARS-1-SPEC.md §4.3) ----------------------------------
    def _commit(self, scope: str, parent: str, governing: V.Cell, a: dict[bytes, bytes], cells: list,
                sk: bytes | None = None) -> str:
        sk = sk or self.sk1
        c = self.repo.build_candidate_commit(scope, a, cells, [V.Seal.sign(sk, x.id, governing.id) for x in cells],
                                             parent_commit=parent)
        self.repo.admit_and_advance(scope, c, expected_old=parent)
        return c

    def _r2_03(self) -> tuple[tuple[str, int], V.Cell, V.Cell]:
        """Codex R2-03 as a chain under v2 rules, scope `cx`: a foreign cell Y, accepted, holds as an opaque `digest`
        the id of a cell X of its own origin born after it. v1 reads every payload or slot equal to a cell id as a
        reference, so X becomes Accepted through Y; v2 reads a `digest` field as a value, so X is not.
        Returns (tip, X's index in the v2 kernel input), Y and X."""
        a = {**V.STD_SCHEMA_ATOMS, V.H_LENS_KERNEL_V2: V.KERNEL2_ATOM}
        pol = self._pol(a, 1, [self.pk1])
        s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(a, V.atom_utf8("cx/SCOPE")),
                    self._put_atom(a, V.atom_utf8("counterexample R2-03")), slots=(pol, pol, V.H_LENS_KERNEL_V2))
        c0 = self.repo.build_candidate_commit("cx", a, [*V.STD_SCHEMAS.values(), s0],
                                              [V.Seal.sign(self.sk1, s0.id, s0.id)], parent_commit=None)
        self.repo.admit_and_advance("cx", c0, expected_old=None)
        b: dict[bytes, bytes] = {}
        put = lambda raw: self._put_atom(b, raw)  # noqa: E731
        ppol = self._pol(b, 1, [self.pk_peer])
        sp = V.Cell(V.H_SCHEMA["scope"], put(V.atom_utf8("peerB/SCOPE")), put(V.atom_utf8("peerB")),
                    slots=(ppol, ppol, V.H_LENS_KERNEL))
        opaque = V.Cell(V.H_META_SCHEMA, put(V.atom_utf8("cx/opaque")), V.H_EMPTY,
                        slots=(put(V.atom_utf8("value:digest")),))
        xa: dict[bytes, bytes] = {}
        x = self._axiom(xa, "peerB/x", "born after the digest that names it")
        y = V.Cell(opaque.id, put(V.atom_utf8("peerB/y")), put(V.atom_utf8("y")), slots=(x.id,))
        acc = V.Cell(V.H_SCHEMA["acceptance"], put(V.atom_utf8("cx/accept.y")), y.id,
                     slots=(put(V.atom_utf8("peerB")), sp.id))
        c1 = self.repo.build_candidate_commit("cx", b, [sp, opaque, y, acc], [
            V.Seal.sign(self.sk_peer, sp.id, sp.id), V.Seal.sign(self.sk1, opaque.id, s0.id),
            V.Seal.sign(self.sk_peer, y.id, sp.id), V.Seal.sign(self.sk1, acc.id, s0.id)], parent_commit=c0)
        self.repo.admit_and_advance("cx", c1, expected_old=c0)
        c2 = self.repo.build_candidate_commit("cx", xa, [x], [V.Seal.sign(self.sk_peer, x.id, sp.id)], parent_commit=c1)
        try:
            self.repo.admit_and_advance("cx", c2, expected_old=c1)
        except V.VarsError as e:
            self.fail(f"a digest written in a v2 epoch vetoed the later cell it names: {e}")
        order = self.repo.rules_output("cx", c2, V.H_LENS_KERNEL_V2)[1]["order"]
        self.cx_y, self.cx_s0 = y, s0
        return (c2, order.index(x.id)), y, x

    def _change_rules(self, scope: str, parent: str, base: V.Cell, new_rules: bytes, sks: list[bytes],
                      cx: tuple[str, int], *, label: str = "v2", fields: "list[str] | None" = None,
                      override: "dict | None" = None, decision_sks: "list[bytes] | None" = None,
                      rotate: bool = True, decide: bool = True, twice: bool = False,
                      schema: bool = True, cx_scope: str = "cx") -> tuple[str, V.Cell, "V.Cell | None"]:
        """A candidate commit (not admitted) rotating `scope` from `base` to a scope naming `new_rules`, with a
        rules-change decision whose digests are the gate's own replay; `override` then replaces fields by name
        (a value, or a function of `put`), and `fields` builds it on a schema with only those fields."""
        cx_tip, cx_cell = cx
        a = dict(V.RULES_ATOMS)
        put = lambda raw: self._put_atom(a, raw)  # noqa: E731
        sch, sch_atoms = V.rules_change_schema(scope)
        a.update(sch_atoms)
        if fields is not None:
            sch = V.Cell(V.H_META_SCHEMA, sch.h_slot_name, V.H_EMPTY, slots=tuple(put(V.atom_utf8(f)) for f in fields))
        ev = self.repo.rules_change_evidence(scope, parent, base.slots[2], new_rules, cx_scope, cx_tip)
        vals = {"old_rules": base.slots[2], "new_rules": new_rules, "basis": put(V.atom_utf8(parent)),
                "reproduce": ev["reproduce"], "counterexample_scope": put(V.atom_utf8(cx_scope)),
                "counterexample": put(V.atom_utf8(cx_tip)), "cell": put(V.atom_u64(cx_cell)),
                "status": put(V.atom_u64(0)), "right": put(V.atom_u64(0)),  # X is not Accepted
                "refutes": ev["refutes"], "latches": ev["latches"]}
        for k, v in (override or {}).items():
            vals[k] = v(put) if callable(v) else v
        names = [f.split(":")[0] for f in (fields or V.RULES_CHANGE_FIELDS)]

        def decision(tag: str) -> V.Cell:
            return V.Cell(sch.id, put(V.atom_utf8(f"{scope}/rules-change/{label}{tag}")),
                          put(V.atom_utf8(f"{scope} moves to rules {new_rules.hex()[:12]}: Codex R2-03{tag}")),
                          slots=tuple(vals[n] for n in names))

        s = V.Cell(V.H_SCHEMA["scope"], put(V.atom_utf8(f"{scope}/SCOPE")), put(V.atom_utf8(f"{scope} under {label}")),
                   h_supersedes=self._hv(a, [base.id]), h_loss=put(V.atom_utf8(f"rules change to {label}")),
                   slots=(base.slots[0], base.slots[1], new_rules))
        ds = ([decision("")] if decide else []) + ([decision(".again")] if twice else [])
        cells = ds + ([s] if rotate else []) + ([sch] if schema and ds else [])
        seals = [V.Seal.sign(k, s.id, base.id) for k in sks] if rotate else []
        seals += [V.Seal.sign(k, d.id, base.id) for d in ds for k in (decision_sks or sks)]
        seals += [V.Seal.sign(sks[0], sch.id, base.id)] if schema and ds else []
        c = self.repo.build_candidate_commit(scope, a, cells, seals, parent_commit=parent)
        return c, s, (ds[0] if ds else None)

    def _gate_refuses(self, regex: str, scope: str, cand: str, parent: str) -> None:
        """The gate refuses `cand` and its ref does not move; by a named check, not by its net for crashes (an
        exception turned into a refusal says that the check meant to name the reason is missing: G3), and the refusal
        says `regex`. Under MINDS_REFUSAL=semantic (tools/run_mutants.py) only the refusal and the ref are asked: a
        mutant this mode does not catch has lost the named reason, not the refusal (Codex, challenge of the G3
        closure, 2026-10-28)."""
        before = self.repo.ref_commit(scope)
        with self.assertRaises(V.VarsError) as refused:
            self.repo.admit_and_advance(scope, cand, expected_old=parent)
        self.assertEqual(self.repo.ref_commit(scope), before, "a refusal moved the ref")
        if os.environ.get("MINDS_REFUSAL") == "semantic":
            return
        self.assertNotRegex(str(refused.exception), r"^malformed (commit|hypothesis) refused \(",
                            "refused by the net for crashes, not by a named check")
        with self.assertRaisesRegex(V.VarsError, regex):
            self.repo.admit_and_advance(scope, cand, expected_old=parent)

    def _rules_change_fixture(self) -> tuple[tuple[str, int], str, V.Cell]:
        cx, _, _ = self._r2_03()
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        c1 = self._commit("core", c0, s0, a, [self._axiom(a, "core/fact", "a fact")])
        return cx, c1, s0

    def test_47_rules_change_admits_a_rotation_whose_decision_replays(self) -> None:
        """§4.3: a rotation v1 -> v2 is admitted with a rules-change decision whose three computations the gate
        replays: the new rules reproduce the history, refute the old on Codex R2-03, and keep every latch."""
        cx, c1, s0 = self._rules_change_fixture()
        ev = self.repo.rules_change_evidence("core", c1, V.H_LENS_KERNEL, V.H_LENS_KERNEL_V2, "cx", cx[0])
        old_cx, new_cx = ev["counterexample"]
        x = new_cx["order"][cx[1]]
        self.assertEqual((old_cx["status"][x] & 1, new_cx["status"][x] & 1), (1, 0),
                         "R2-03: under v1 the digest makes X Accepted, under v2 it does not")
        self.assertEqual(ev["basis"][0]["status"], ev["basis"][1]["status"])

        cand, s1, d = self._change_rules("core", c1, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        lens = self.repo.lens("core")
        self.assertEqual(lens["rules"], V.H_LENS_KERNEL, "the rotation commit is still in the old epoch")
        self.assertTrue(lens["active"][d.id] and lens["active"][s1.id])
        a: dict[bytes, bytes] = {}
        self._commit("core", cand, s1, a, [self._axiom(a, "core/after", "after the change")])
        lens = self.repo.lens("core")
        self.assertEqual(lens["rules"], V.H_LENS_KERNEL_V2)
        self.assertEqual(struct.unpack_from("<I", lens["kernel_input"])[0], V.KERNEL2_MAGIC)

    def test_48_rules_change_needs_its_decision(self) -> None:
        """A rotation to other rules without a rules-change decision is refused, and so is one whose decision lacks
        the fields of (a), (b) or (c) (another schema, so no decision), names other rules or another basis, lacks
        the admission quorum, comes twice, or comes without the rotation it decides."""
        cx, c1, s0 = self._rules_change_fixture()
        V2 = V.H_LENS_KERNEL_V2
        need = "exactly one rules-change decision"
        self._gate_refuses(need, "core", self._change_rules("core", c1, s0, V2, [self.sk1], cx, decide=False)[0], c1)
        for drop in ({"reproduce"}, {"counterexample_scope", "counterexample", "cell", "status", "right", "refutes"},
                     {"latches"}):
            fields = [f for f in V.RULES_CHANGE_FIELDS if f.split(":")[0] not in drop]
            self._gate_refuses(need, "core", self._change_rules("core", c1, s0, V2, [self.sk1], cx, fields=fields)[0], c1)
        self._gate_refuses(need, "core", self._change_rules("core", c1, s0, V2, [self.sk1], cx, twice=True)[0], c1)
        self._gate_refuses("comes only with the rotation", "core",
                      self._change_rules("core", c1, s0, V2, [self.sk1], cx, rotate=False)[0], c1)
        self._gate_refuses("other rules than those the rotation changes", "core",
                      self._change_rules("core", c1, s0, V2, [self.sk1], cx,
                                         override={"old_rules": V2})[0], c1)
        self._gate_refuses("basis is not the chain so far", "core",
                      self._change_rules("core", c1, s0, V2, [self.sk1], cx,
                                         override={"basis": lambda put: put(V.atom_utf8("0" * 40))})[0], c1)
        # a 2-of-2 roster: the rotation carries both seals, the decision only one
        q0, t0, _ = self._bootstrap_genesis("q", adm_threshold=2)
        self._gate_refuses("lacks the governing scope's admission quorum", "q",
                      self._change_rules("q", q0, t0, V2, [self.sk1, self.sk2], cx, decision_sks=[self.sk1])[0], q0)
        cand, _, _ = self._change_rules("q", q0, t0, V2, [self.sk1, self.sk2], cx)
        self.repo.admit_and_advance("q", cand, expected_old=q0)

    def test_49_rules_change_a_reproduces_the_history(self) -> None:
        """(a): a reproduce digest other than the replay's is refused, and so are new rules that change a status of
        the chain so far (a stand-in that flips one status byte of the replay), digests notwithstanding."""
        cx, c1, s0 = self._rules_change_fixture()
        V2 = V.H_LENS_KERNEL_V2
        self._gate_refuses(r"\(a\): the decision's reproduce digest", "core",
                      self._change_rules("core", c1, s0, V2, [self.sk1], cx, override={"reproduce": bytes(32)})[0], c1)
        real = self.repo.rules_output

        def flips_a_status(scope, tip, rules):
            out, read = real(scope, tip, rules)
            if scope == "core" and rules == V2:
                read = {**read, "status": {**read["status"], s0.id: read["status"][s0.id] ^ 0x40}}
            return out, read

        self.repo.rules_output = flips_a_status
        try:
            self._gate_refuses(r"\(a\): the new rules do not reproduce", "core",
                          self._change_rules("core", c1, s0, V2, [self.sk1], cx)[0], c1)
        finally:
            del self.repo.rules_output

    def test_50_rules_change_b_refutes_the_old_rules(self) -> None:
        """(b): the counterexample must be a chain the gate admits, its digest the replay's, and the named status
        must be one the new rules give right and the old rules wrong."""
        cx, c1, s0 = self._rules_change_fixture()
        V2 = V.H_LENS_KERNEL_V2
        attempt = lambda **o: self._change_rules("core", c1, s0, V2, [self.sk1], cx, override=o)[0]  # noqa: E731
        self._gate_refuses(r"\(b\): the decision's refutes digest", "core", attempt(refutes=bytes(32)), c1)
        self._gate_refuses(r"\(b\): the new rules do not give", "core",
                      attempt(right=lambda put: put(V.atom_u64(1))), c1)
        y_ix = self.repo.rules_output("cx", cx[0], V2)[1]["order"].index(self.cx_y.id)
        self._gate_refuses(r"\(b\): the old rules give that verdict too", "core",
                      attempt(cell=lambda put: put(V.atom_u64(y_ix)), right=lambda put: put(V.atom_u64(1))), c1)
        for o in ({"cell": 10_000}, {"status": 7}, {"right": 2}):
            (k, v), = o.items()
            self._gate_refuses(r"\(b\): the decision names no status", "core",
                          attempt(**{k: lambda put, v=v: put(V.atom_u64(v))}), c1)
        # a counterexample tip whose chain the gate refuses: an unsealed cell on top of the R2-03 chain
        ua: dict[bytes, bytes] = {}
        bad_tip = self.repo.build_candidate_commit("cx", ua, [self._axiom(ua, "cx/unsealed", "no seal")], [],
                                                   parent_commit=cx[0])
        self._gate_refuses("lacks a valid Seal", "core", attempt(counterexample=lambda put: put(V.atom_utf8(bad_tip))), c1)
        # either rules refusing either log refuses the rotation (a stand-in: the old rules refuse the counterexample)
        honest, real = attempt(), self.repo.rules_output

        def refuses(scope, tip, rules):
            if scope == "cx" and rules == V.H_LENS_KERNEL:
                raise V.KernelRefusal(-2)
            return real(scope, tip, rules)

        self.repo.rules_output = refuses
        try:
            self._gate_refuses("rules change: the old rules over the counterexample: rules kernel E-2", "core", honest, c1)
        finally:
            del self.repo.rules_output

    def test_51_rules_change_c_latches_only_grow(self) -> None:
        """(c): a latches digest other than the replay's is refused, and so are new rules that drop a latch the old
        rules set, over the chain so far or over the counterexample, while every status is reproduced."""
        cx, c1, s0 = self._rules_change_fixture()
        V2 = V.H_LENS_KERNEL_V2
        self._gate_refuses(r"\(c\): the decision's latches digest", "core",
                      self._change_rules("core", c1, s0, V2, [self.sk1], cx, override={"latches": bytes(32)})[0], c1)
        real = self.repo.rules_output
        for on in ("core", "cx"):
            def drops_a_latch(scope, tip, rules, on=on):
                out, read = real(scope, tip, rules)
                if scope == on and rules == V2:
                    auth = dict(read["auth"])
                    auth[next(k for k, v in auth.items() if v and k not in V.STD_SCHEMA_IDS)] = 0
                    read = {**read, "auth": auth}
                return out, read

            self.repo.rules_output = drops_a_latch
            try:
                self._gate_refuses(r"\(c\): a latch the old rules set is lost", "core",
                              self._change_rules("core", c1, s0, V2, [self.sk1], cx)[0], c1)
            finally:
                del self.repo.rules_output

    def test_52_rules_never_rotate_back_to_v1(self) -> None:
        """A rotation from v2 back to v1 is refused (kernel E-25 and its twin), with or without a decision; a
        rotation that keeps v2 needs none."""
        cx, c1, s0 = self._rules_change_fixture()
        cand, s1, _ = self._change_rules("core", c1, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        for decide in (True, False):
            back, _, _ = self._change_rules("core", cand, s1, V.H_LENS_KERNEL, [self.sk1], cx, label="back",
                                            decide=decide, schema=False)
            self._gate_refuses("rules kernel E-25:", "core", back, cand)
        again, _, _ = self._change_rules("core", cand, s1, V.H_LENS_KERNEL_V2, [self.sk1], cx, label="v2-again",
                                         decide=False)
        self.repo.admit_and_advance("core", again, expected_old=cand)
        self.assertEqual(self.repo.lens("core")["rules"], V.H_LENS_KERNEL_V2)

    def test_53_v1_releases_survive_a_rules_change(self) -> None:
        """tools/minds_chain.py after a rotation to v2 (Monday F40): `release` and `join` keep the governing rules,
        a release projection names its tip's epoch, and v1 projection and attestation bundles made before the
        change still verify against a pinned key; a v2 projection is admitted, and the offline verifier reads it and
        an attestation at its tip (roadmap O4c)."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        pk = V.ed25519_pubkey(sk)
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        cx, _, _ = self._r2_03()
        tip = repo.ref_commit("minds")
        base = repo.read_cas_tree(tip)[1][mc.governing_scope(repo)]
        cand, _, _ = self._change_rules("minds", tip, base, V.H_LENS_KERNEL_V2, [sk], cx)
        self.repo.admit_and_advance("minds", cand, expected_old=tip)
        self.assertEqual(mc.governing_rules(repo), V.H_LENS_KERNEL_V2)

        def admitted(step, *args):
            try:
                return step(self.repo_path, sk, *args)
            except V.VarsError as e:
                self.fail(f"{step.__name__} after the change to v2 was refused: {e}")

        _, r3 = admitted(mc.release, "c" * 40, ["x OK"])  # its projection's tip is the rotation: a v1 epoch
        _, r4 = admitted(mc.release, "d" * 40, ["x OK"])  # its projection's tip is in the v2 epoch
        rows = {r["name"]: r for r in mc.show(self.repo_path)}
        self.assertIn(f"rules@{V.H_LENS_KERNEL_V2.hex()}", rows["minds/release/cccccccccccc"]["statement"])
        cells = repo.read_cas_tree(repo.ref_commit("minds"))[1]
        self.assertEqual(cells[r3["projection"]].slots[1], V.H_LENS_KERNEL)
        self.assertEqual(cells[r4["projection"]].slots[1], V.H_LENS_KERNEL_V2)
        admitted(mc.join, V.ed25519_pubkey(sk2), "second")
        self.assertEqual(mc.governing_rules(repo), V.H_LENS_KERNEL_V2, "a membership rotation keeps the rules")

        got = V.verify_projection(json.loads(json.dumps(V.export_projection(repo, "minds", r2["projection"]))),
                                  require=[pk])
        self.assertTrue(got["witnessed"] and got["data_ok"] and not got["required_missing"])
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertTrue(V.verify_attestation(b, require=[pk])["accepted"])
        self.assertTrue(repo.lens("minds")["settled"][r4["projection"]])
        got = V.verify_projection(json.loads(json.dumps(V.export_projection(repo, "minds", r4["projection"]))),
                                  require=[pk])
        self.assertEqual((got["rules_status"], got["witnessed"], got["required_missing"]), ("known", True, []),
                         "the offline verifier reads a v2 projection")
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r3["decision"], r4["projection"])))
        got = V.verify_attestation(b, require=[pk])
        self.assertEqual((got["evidence"], got["accepted"]), ("complete_at_tip", True), "and an attestation at its tip")

    def test_54_rules_v2_keep_an_opaque_digest_opaque(self) -> None:
        """RULES-V2: after the change to v2, a digest equal to a later cell's id stays opaque and vetoes nothing; the
        same digest written in the v1 epoch still refuses that cell, after the change too."""
        cx, c1, s0 = self._rules_change_fixture()
        fa: dict[bytes, bytes] = {}
        planned_v1 = self._axiom(fa, "core/planned-1", "planned in v1")
        planned_v2 = self._axiom(fa, "core/planned-2", "planned in v2")
        a: dict[bytes, bytes] = {}
        schema = V.Cell(V.H_META_SCHEMA, self._put_atom(a, V.atom_utf8("core/opaque-schema")), V.H_EMPTY,
                        slots=(self._put_atom(a, V.atom_utf8("value:digest")),))
        holder1 = V.Cell(schema.id, self._put_atom(a, V.atom_utf8("core/holder-1")), self._put_atom(a, V.atom_utf8("h1")),
                         slots=(planned_v1.id,))
        c2 = self._commit("core", c1, s0, a, [schema, holder1])
        cand, s1, _ = self._change_rules("core", c2, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c2)
        a3: dict[bytes, bytes] = {}
        holder2 = V.Cell(schema.id, self._put_atom(a3, V.atom_utf8("core/holder-2")),
                         self._put_atom(a3, V.atom_utf8("h2")), slots=(planned_v2.id,))
        c3 = self._commit("core", cand, s1, a3, [holder2])
        try:
            c4 = self._commit("core", c3, s1, dict(fa), [planned_v2])
        except V.VarsError as e:
            self.fail(f"a digest written in the v2 epoch vetoed the cell it names: {e}")
        fold = self.repo._evaluate_commit_chain("core", self.repo.commit_chain(c4))
        self.assertEqual(fold["value_refs"][holder2.id], [], "a v2 digest is never a reference")
        self.assertEqual(fold["value_refs"][holder1.id], [], "nor is a v1 digest naming no cell yet")
        self.assertTrue(self.repo.lens("core")["active"][planned_v2.id])
        late = self.repo.build_candidate_commit("core", dict(fa), [planned_v1],
                                                [V.Seal.sign(self.sk1, planned_v1.id, s1.id)], parent_commit=c4)
        self._gate_refuses("later-born cell", "core", late, c4)

    def test_55_rules_v2_read_references_by_type(self) -> None:
        """RULES-V2: a v2-born cell's references are its typed positions (a `cell` field); `hash` and `digest`
        values naming existing cells are not. A v1-born cell keeps v1's reading under v2."""
        cx, c1, s0 = self._rules_change_fixture()
        a: dict[bytes, bytes] = {}
        target = self._axiom(a, "core/target", "target")
        schema = V.Cell(V.H_META_SCHEMA, self._put_atom(a, V.atom_utf8("core/mixed-schema")), V.H_EMPTY,
                        slots=tuple(self._put_atom(a, V.atom_utf8(d)) for d in ("link:cell", "d:digest", "h:hash")))
        old = V.Cell(schema.id, self._put_atom(a, V.atom_utf8("core/old")), target.id, slots=(target.id,) * 3)
        c2 = self._commit("core", c1, s0, a, [target, schema, old])
        cand, s1, _ = self._change_rules("core", c2, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c2)
        a3: dict[bytes, bytes] = {}
        new = V.Cell(schema.id, self._put_atom(a3, V.atom_utf8("core/new")), target.id, slots=(target.id,) * 3)
        c3 = self._commit("core", cand, s1, a3, [new])
        fold = self.repo._evaluate_commit_chain("core", self.repo.commit_chain(c3))
        self.assertEqual(fold["rules"], V.H_LENS_KERNEL_V2)
        self.assertEqual(fold["value_refs"][new.id], [(1, target.id)], "only the `cell` field is a reference")
        self.assertEqual(fold["value_refs"][old.id], [(p, target.id) for p in range(4)],
                         "v1-born: the payload and every slot")

    def test_56_rules_v2_kernel_checks_the_reference_list(self) -> None:
        """The v2 module recomputes every cell's reference positions and refuses an input whose list differs, and a
        v1-encoded input; over a log wholly in v1 epochs it gives v1's output byte for byte."""
        cx, c1, s0 = self._rules_change_fixture()
        a: dict[bytes, bytes] = {}
        target = self._axiom(a, "core/target", "target")
        schema = V.Cell(V.H_META_SCHEMA, self._put_atom(a, V.atom_utf8("core/link-schema")), V.H_EMPTY,
                        slots=(self._put_atom(a, V.atom_utf8("link:cell")), self._put_atom(a, V.atom_utf8("d:digest"))))
        c2 = self._commit("core", c1, s0, a, [target, schema])
        # a v1-born cell that v1 and typed v2 read differently: its digest slot holds a cell's id
        av: dict[bytes, bytes] = {}
        older = V.Cell(schema.id, self._put_atom(av, V.atom_utf8("core/older")), self._put_atom(av, V.atom_utf8("v1")),
                       slots=(target.id, target.id))
        c2 = self._commit("core", c2, s0, av, [older])
        v1_deltas = self.repo.chain_deltas(self.repo.commit_chain(c2))
        module2 = os.environ.get("MINDS_KERNEL2_WASM")  # a mutant of kernel2/ built by tools/run_mutants.py
        run1 = V.kernel_runner(V.H_LENS_KERNEL).run
        runner2 = V.KernelRunner(V.H_LENS_KERNEL_V2, Path(module2)) if module2 else V.kernel_runner(V.H_LENS_KERNEL_V2)
        if module2:
            self.addCleanup(runner2.close)
        run2 = runner2.run
        try:
            self.assertEqual(run2(V.kernel_facts("core", v1_deltas, V.H_LENS_KERNEL_V2)[0]),
                             run1(V.kernel_facts("core", v1_deltas)[0]))
        except V.KernelRefusal as e:
            self.fail(f"v2 refuses a log wholly in v1 epochs: {e}")
        with self.assertRaisesRegex(V.KernelRefusal, "E-1:"):
            run2(V.kernel_facts("core", v1_deltas)[0])
        cand, s1, _ = self._change_rules("core", c2, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c2)
        a3: dict[bytes, bytes] = {}
        linker = V.Cell(schema.id, self._put_atom(a3, V.atom_utf8("core/linker")), self._put_atom(a3, V.atom_utf8("x")),
                        slots=(target.id, target.id))
        c3 = self._commit("core", cand, s1, a3, [linker])
        deltas = self.repo.chain_deltas(self.repo.commit_chain(c3))
        try:
            run2(V.kernel_facts("core", deltas)[0])  # the honest encoding is accepted
        except V.KernelRefusal as e:
            self.fail(f"v2 refuses the honest encoding: {e}")
        real = V.cell_refs
        try:
            for fake, why in ((lambda c, cells, atoms, v1: [], "dropped"),
                              (lambda c, cells, atoms, v1: real(c, cells, atoms, True), "untyped added")):
                V.cell_refs = lambda c, cells, atoms, v1, f=fake: f(c, cells, atoms, v1) if c.id == linker.id \
                    else real(c, cells, atoms, v1)
                with self.assertRaisesRegex(V.KernelRefusal, "E-6:", msg=why):
                    run2(V.kernel_facts("core", deltas)[0])
        finally:
            V.cell_refs = real

    def test_57_rules_v2_from_genesis(self) -> None:
        """A scope may start under v2 without a decision: its genesis stores the module and names it. Projections
        name the rules of their tip's epoch."""
        atoms = {**V.STD_SCHEMA_ATOMS, V.H_LENS_KERNEL_V2: V.KERNEL2_ATOM}
        pol = self._pol(atoms, 1, [self.pk1])
        s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(atoms, V.atom_utf8("core/SCOPE")),
                    self._put_atom(atoms, V.atom_utf8("core")), slots=(pol, pol, V.H_LENS_KERNEL_V2))
        c0 = self.repo.build_candidate_commit("core", atoms, [*V.STD_SCHEMAS.values(), s0],
                                              [V.Seal.sign(self.sk1, s0.id, s0.id)], parent_commit=None)
        self.repo.admit_and_advance("core", c0, expected_old=None)
        lens = self.repo.lens("core")
        self.assertEqual(lens["rules"], V.H_LENS_KERNEL_V2)
        self.assertTrue(lens["active"][s0.id])
        # rules this host does not implement are refused, even as a stored wasm module
        other = {**atoms, V.sha256(b"\0asm\1\0\0\0"): b"\0asm\1\0\0\0"}
        s9 = V.Cell(V.H_SCHEMA["scope"], s0.h_slot_name, s0.h_payload, slots=(pol, pol, V.sha256(b"\0asm\1\0\0\0")))
        self._gate_refuses("rules this host does not implement", "other", self.repo.build_candidate_commit(
            "other", other, [*V.STD_SCHEMAS.values(), s9], [V.Seal.sign(self.sk1, s9.id, s9.id)], parent_commit=None), None)
        h_in, h_state = self.repo.projection_digests("core", c0)
        for rules, ok in ((V.H_LENS_KERNEL, False), (V.H_LENS_KERNEL_V2, True)):
            pa: dict[bytes, bytes] = {}
            p = V.Cell(V.H_SCHEMA["projection"], self._put_atom(pa, V.atom_utf8("core/p")), V.H_EMPTY,
                       slots=(self._put_atom(pa, V.atom_utf8(c0)), rules, h_in, h_state, pol))
            c = self.repo.build_candidate_commit("core", pa, [p], [V.Seal.sign(self.sk1, p.id, s0.id)], parent_commit=c0)
            if ok:
                self.repo.admit_and_advance("core", c, expected_old=c0)
            else:
                self._gate_refuses("rules than those of its tip's epoch", "core", c, c0)

    def test_58_release_checks_rebuild_every_rules_module(self) -> None:
        """Monday F41: a release rebuilds every rules module its commit carries; each must hash to the identity its
        commit pins, and the rules the release names must be among them (an older commit without kernel2/ checks
        kernel/; one whose kernel2/ was a draft of v2 checks it against its own pin)."""
        mc = self._minds_chain()
        root = Path(self.tmp.name) / "wt"
        built = {"kernel": V.KERNEL_ATOM, "kernel2": V.KERNEL2_ATOM, "commit-bound": V.KERNEL1B_ATOM}

        def fake_cargo(cmd, cwd):
            out = cwd / "target" / "wasm32-unknown-unknown" / "release"
            out.mkdir(parents=True, exist_ok=True)
            (out / ("vars_lens.wasm" if cwd.name == "kernel" else "vars_lens2.wasm")).write_bytes(
                built[next((a for a in cmd if a.startswith("commit-bound")), cwd.name)])
            return True

        (root / "kernel").mkdir(parents=True)
        self.assertEqual(mc.kernel_checks(root, V.H_LENS_KERNEL, fake_cargo),
                         [("kernel rebuild hashes to H_LENS_KERNEL", True), ("the released rules are rebuilt here", True)])
        self.assertFalse(mc.kernel_checks(root, V.H_LENS_KERNEL_V2, fake_cargo)[-1][1])
        (root / "kernel2").mkdir()
        self.assertEqual(mc.kernel_checks(root, V.H_LENS_KERNEL_V2, fake_cargo),
                         [("kernel rebuild hashes to H_LENS_KERNEL", True),
                          ("kernel2 rebuild hashes to H_LENS_KERNEL_V2", True), ("the released rules are rebuilt here", True)])
        built["kernel2"] = V.KERNEL2_ATOM + b"\x00"
        self.assertEqual(mc.kernel_checks(root, V.H_LENS_KERNEL, fake_cargo),
                         [("kernel rebuild hashes to H_LENS_KERNEL", True),
                          ("kernel2 rebuild hashes to H_LENS_KERNEL_V2", False), ("the released rules are rebuilt here", True)])
        # a commit carrying kernel/lens1b.wasm rebuilds it with the commit-bound feature, after hashing kernel/'s v1
        (root / "kernel" / "lens1b.wasm").write_bytes(V.KERNEL1B_ATOM)
        self.assertEqual(mc.kernel_checks(root, V.H_LENS_KERNEL_V1B, fake_cargo),
                         [("kernel rebuild hashes to H_LENS_KERNEL", True),
                          ("kernel2 rebuild hashes to H_LENS_KERNEL_V2", False),
                          ("kernel/lens1b.wasm rebuild hashes to H_LENS_KERNEL_V1B", True),
                          ("the released rules are rebuilt here", True)])
        built["commit-bound"] = V.KERNEL_ATOM
        self.assertFalse(mc.kernel_checks(root, V.H_LENS_KERNEL_V1B, fake_cargo)[-2][1])

        # an older commit pins its own kernel2 (v2 was built in steps: 7e1368bc at 63ceffd, 0276c165 at dddd3ae), and a
        # release is checked against its own commit's pin, not this verifier's (antigravity's finding, 2026-11-12)
        built["commit-bound"] = V.KERNEL1B_ATOM
        built["kernel2"] = draft = V.KERNEL2_ATOM + b"draft"
        (root / "vars1.py").write_text(f'H_LENS_KERNEL_V2 = bytes.fromhex("{V.sha256(draft).hex()}")\n')
        self.assertEqual(mc.commit_pins(root), {"H_LENS_KERNEL_V2": V.sha256(draft)})
        rows = mc.kernel_checks(root, V.H_LENS_KERNEL, fake_cargo)
        self.assertEqual(rows[1], ("kernel2 rebuild hashes to H_LENS_KERNEL_V2", True))
        self.assertEqual(rows[-1], ("the released rules are rebuilt here", True), "its released rules, v1, rebuild")
        self.assertFalse(mc.kernel_checks(root, V.H_LENS_KERNEL_V2, fake_cargo)[-1][1], "a release naming today's v2 does not")
        # from 2026-10-28 on the table of verify/minds_verify.py pins them, and it comes first
        (root / "verify").mkdir()
        (root / "verify" / "minds_verify.py").write_text(
            f'KNOWN_RULES_TABLE = """\n{V.H_LENS_KERNEL_V2.hex()} v2 H_LENS_KERNEL_V2\n"""\n')
        self.assertEqual(mc.commit_pins(root), {"H_LENS_KERNEL_V2": V.H_LENS_KERNEL_V2})
        self.assertFalse(mc.kernel_checks(root, V.H_LENS_KERNEL, fake_cargo)[1][1], "the draft is not its commit's pin")

    def test_59_a_counterexample_is_named_by_its_full_commit_id(self) -> None:
        """Review AMEND P1 on 2b82da8: the counterexample field must hold a full commit id, never a ref, an
        abbreviation, a revision expression or another object; a decision so pinned replays, fresh and warm, after
        the counterexample's ref moves on or is deleted."""
        cx, c1, s0 = self._rules_change_fixture()
        V2 = V.H_LENS_KERNEL_V2
        tree = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{cx[0]}^{{tree}}"],
                              capture_output=True, text=True, check=True).stdout.strip()
        git = lambda *a: subprocess.run(["git", "-C", str(self.repo_path), *a], check=True)  # noqa: E731
        hex_refs = ("a" * 64, "b" * 40)  # hex-named refs: of the other length a ref, of the native length an id
        for h in hex_refs:
            git("update-ref", f"refs/heads/{h}", cx[0])
        git("-c", "user.name=t", "-c", "user.email=t@t", "tag", "-a", "-m", "an annotated tag", "cx-tag", cx[0])
        tag = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", "cx-tag"], capture_output=True, text=True,
                             check=True).stdout.strip()
        for name in ("refs/vars/heads/cx", cx[0][:12], f"{cx[0]}^{{commit}}", cx[0].upper(), "--all", tree, tag,
                     *hex_refs):
            attempt = self._change_rules("core", c1, s0, V2, [self.sk1], cx,
                                         override={"counterexample": lambda put, n=name: put(V.atom_utf8(n))})[0]
            # a native-length hex id of no object here names a commit this repository lacks: missing evidence, refused
            missing = name == "b" * 40
            with self.assertRaises(V.VarsError) as got:
                self.repo.admit_and_advance("core", attempt, expected_old=c1)
            self.assertEqual(type(got.exception), V.EvidenceMissing if missing else V.VarsError, str(got.exception))
            self.assertRegex(str(got.exception),
                             "is not in this repository" if missing else "counterexample is not a full commit id")
        cand, _, _ = self._change_rules("core", c1, s0, V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        # the counterexample's scope moves on with a cell that changes the rules' output there, and the hex-named refs
        # follow it; then the refs are deleted: the objects stay, the decision still replays
        before = self.repo.rules_output("cx", cx[0], V2)[0]
        a: dict[bytes, bytes] = {}
        late = self._axiom(a, "cx/later", "a later cell of the counterexample's scope")
        later = self.repo.build_candidate_commit("cx", a, [late], [V.Seal.sign(self.sk1, late.id, self.cx_s0.id)],
                                                 parent_commit=cx[0])
        self.repo.admit_and_advance("cx", later, expected_old=cx[0])
        self.assertNotEqual(self.repo.rules_output("cx", later, V2)[0], before, "the moved ref names other evidence")
        for h in hex_refs:
            git("update-ref", f"refs/heads/{h}", later)
        for moved in ("advanced", "deleted"):
            for gate in (self.repo, V.GitVarsRepo(self.repo_path)):
                try:
                    gate.check_chain("core", cand)
                except V.VarsError as e:
                    self.fail(f"after the counterexample's ref was {moved}, a {'warm' if gate is self.repo else 'fresh'} "
                              f"gate refuses the admitted rotation: {e}")
            for ref in ("refs/vars/heads/cx", *(f"refs/heads/{h}" for h in hex_refs)):
                git("update-ref", "-d", ref)

    def test_60_the_gate_names_commits_by_canonical_id(self) -> None:
        """Review round 2: the gate and the chain reader accept a commit only by its canonical id in this repository's
        object format. A candidate, a parent or a chain tip given as a ref, a hex-named ref or an abbreviation is
        refused, so what the gate checked is what the ref records."""
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        ax = self._axiom(a, "core/fact", "a fact")
        cand = self.repo.build_candidate_commit("core", a, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id)], parent_commit=c0)
        git = lambda *a: subprocess.run(["git", "-C", str(self.repo_path), *a], check=True)  # noqa: E731
        for h in ("refs/heads/cand", "a" * 64):
            git("update-ref", h if h.startswith("refs/") else f"refs/heads/{h}", cand)
        for name in ("refs/heads/cand", "a" * 64, cand[:12], "refs/vars/heads/core"):
            with self.assertRaisesRegex(V.VarsError, "not the full commit id", msg=name):
                self.repo.commit_chain(name)
        for name in ("refs/heads/cand", "a" * 64, cand[:12]):
            self._gate_refuses("not the full commit id", "core", name, c0)
        git("update-ref", "refs/heads/old", c0)
        with self.assertRaisesRegex(V.VarsError, "not the full commit id"):
            self.repo.check_chain("core", "refs/heads/old")
        with self.assertRaisesRegex(V.VarsError, "not the full commit id"):
            self.repo.projection_digests("core", "refs/vars/heads/core")
        self.repo.admit_and_advance("core", cand, expected_old=c0)

    def test_61_release_checks_name_commits_by_canonical_id(self) -> None:
        """Review round 2: `checks_at` checks out a release commit, and extracts sibling pins, only by canonical ids of
        their own repositories (in a SHA-256 repository a 40-hex name may be a ref, or an abbreviation the check
        checkout would resolve), and the spec's Book I pin is a full id, not the abbreviation a same-named ref would
        shadow."""
        mc = self._minds_chain()
        proj = Path(self.tmp.name) / "proj256"

        def repo(name):
            d = proj / name
            d.mkdir(parents=True)
            g = lambda *a: subprocess.run(["git", "-C", str(d), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                          capture_output=True, text=True, check=True).stdout.strip()
            g("init", "-q", "-b", "main", "--object-format=sha256")
            (d / "f").write_text(name)
            g("add", "f")
            g("commit", "-q", "-m", "one")
            return d, g

        minds, gm = repo("minds")
        m1 = gm("rev-parse", "HEAD")
        self.assertEqual(len(m1), 64)
        ref40 = "c" * 40
        gm("update-ref", f"refs/heads/{ref40}", m1)
        ran = []
        real, mc.run_checks = mc.run_checks, lambda root, rules, python=None: (ran.append(root), (["spy OK"], True))[1]
        try:
            with self.assertRaisesRegex(V.VarsError, "not a full commit id"):
                mc.checks_at(minds, m1[:40], V.H_LENS_KERNEL)
            self.assertEqual(ran, [], "no check ran at a commit named by an abbreviation")
            with self.assertRaisesRegex(V.VarsError, "not a full commit id"):
                mc.checks_at(minds, ref40, V.H_LENS_KERNEL)
            self.assertEqual(ran, [], "no check ran at a commit named by a ref")
            sg, gs = repo("sigma-glyph")
            pr, gp = repo("primitives")
            gs("update-ref", f"refs/heads/{ref40}", gs("rev-parse", "HEAD"))
            with self.assertRaisesRegex(V.VarsError, "sigma-glyph pin .* not a full commit id"):
                mc.checks_at(minds, m1, V.H_LENS_KERNEL, {"sigma-glyph": ref40, "primitives": gp("rev-parse", "HEAD")})
            self.assertEqual(ran, [])
            pins = {"sigma-glyph": gs("rev-parse", "HEAD"), "primitives": gp("rev-parse", "HEAD")}
            with self.assertRaisesRegex(V.VarsError, "Book I pin"):  # the spec's pin is no commit of this sibling
                mc.checks_at(minds, m1, V.H_LENS_KERNEL, pins)
            self.assertEqual(ran, [])
            self.assertEqual(mc.checks_at(minds, m1, V.H_LENS_KERNEL), (["spy OK"], True))
        finally:
            mc.run_checks = real
        # releases that pinned sibling checkouts were recorded under the spec's `c864d3e` (2026-10-19); the spec has
        # since moved to sigma-glyph 1.0.1, and their Book I is still compared with the pin they were recorded under
        self.assertEqual(mc.SIGMA_PIN, "c864d3ee01a2fe46c528bd6e9552438e64df5f6b")


    # -- classes of rules change (VARS-1-SPEC.md §4.3, AMENDMENTS.md) -------------------------------------------------
    BUDGET = 10_000_000

    def _fuzz_counterexample(self, commits: int = 84_000_000) -> bytes:
        """The fuzzer's counterexample, rebuilt (its artifact was not kept): a real v1 input, a scope with a fact,
        whose commit count says `commits`. Every other count is bounded by the input's length; this one is not."""
        if not hasattr(self, "_seed_input"):
            c0, s0, _ = self._bootstrap_genesis("seed")
            a: dict[bytes, bytes] = {}
            c1 = self._commit("seed", c0, s0, a, [self._axiom(a, "seed/fact", "a fact")])
            self._seed_input = V.kernel_facts("seed", self.repo.chain_deltas(self.repo.commit_chain(c1)))[0]
        inp = bytearray(self._seed_input)
        inp[0:4] = struct.pack("<I", commits)
        return bytes(inp)

    def _register_rules(self, h: bytes, rules: "V.Rules", atom: bytes) -> None:
        """A rules module as only this test's host implements it (a stand-in), restored after the test."""
        saved = [(d, d.get(h)) for d in (V.RULES, V.RULES_MODULES, V.RULES_ATOMS)]
        V.RULES[h], V.RULES_MODULES[h], V.RULES_ATOMS[h] = rules, rules.path, atom

        def restore() -> None:
            for d, old in saved:
                if old is None:
                    d.pop(h, None)
                else:
                    d[h] = old
        self.addCleanup(restore)

    def _equivalent_v1(self) -> bytes:
        """v1 with other bytes and the same behaviour: lens.wasm with a custom section appended."""
        raw = V.KERNEL_ATOM + b"\x00\x0b\x05minds" + b"same!"
        path = Path(self.tmp.name) / "lens-equivalent.wasm"
        path.write_bytes(raw)
        self._register_rules(V.sha256(raw), V.Rules(path, "v1"), raw)
        return V.sha256(raw)

    def _change(self, kind: str, scope: str, parent: str, base: V.Cell, new_rules: bytes, *, label: str,
                inp: bytes = b"", budget: int = BUDGET, refusal: int = 7, override: "dict | None" = None,
                rotate: bool = True, fields: "list[str] | None" = None,
                extra: "tuple[dict, list] | None" = None) -> tuple[str, V.Cell, V.Cell]:
        """A candidate commit rotating `scope` to `new_rules` with a decision of class `kind` (not `correction`:
        see `_change_rules`), its digests the gate's own replay; `override` replaces fields by name."""
        a = dict(V.RULES_ATOMS)
        put = lambda raw: self._put_atom(a, raw)  # noqa: E731
        sch, sch_atoms = V.rules_change_schema(scope, kind)
        a.update(sch_atoms)
        all_fields = V.RULES_CHANGE_CLASSES[kind][1]
        if fields is not None:
            sch = V.Cell(V.H_META_SCHEMA, sch.h_slot_name, V.H_EMPTY, slots=tuple(put(V.atom_utf8(f)) for f in fields))
        old = base.slots[2]
        vals = {"old_rules": old, "new_rules": new_rules, "basis": put(V.atom_utf8(parent))}
        try:
            vals["reproduce"] = self.repo.rules_change_basis(scope, parent, old, new_rules)["reproduce"]
        except V.VarsError:
            vals["reproduce"] = bytes(32)
        if kind != "equivalent":
            vals.update(input=put(V.atom_kin1(inp)), budget=put(V.atom_u64(budget)), refusal=put(V.atom_u64(refusal)),
                        refutes=self.repo.rules_change_refusal(old, new_rules, inp, min(budget, V.MAX_RULES_BUDGET))["refutes"])
        for k, v in (override or {}).items():
            vals[k] = v(put) if callable(v) else v
        names = [f.split(":")[0] for f in (fields or all_fields)]
        d = V.Cell(sch.id, put(V.atom_utf8(f"{scope}/rules-change/{label}")),
                   put(V.atom_utf8(f"{scope} moves to rules {new_rules.hex()[:12]}: {kind}")),
                   slots=tuple(vals[n] for n in names))
        s = V.Cell(V.H_SCHEMA["scope"], put(V.atom_utf8(f"{scope}/SCOPE")), put(V.atom_utf8(f"{scope} under {label}")),
                   h_supersedes=self._hv(a, [base.id]), h_loss=put(V.atom_utf8(f"rules change to {label}")),
                   slots=(base.slots[0], base.slots[1], new_rules))
        cells = [d, sch] + ([s] if rotate else []) + (list(extra[1]) if extra else [])
        if extra:
            a.update(extra[0])
        seals = [V.Seal.sign(self.sk1, x.id, base.id) for x in cells]
        return self.repo.build_candidate_commit(scope, a, cells, seals, parent_commit=parent), s, d

    def _core(self) -> tuple[str, V.Cell]:
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        return self._commit("core", c0, s0, a, [self._axiom(a, "core/fact", "a fact")]), s0

    def test_62_a_resource_hardening_bounds_the_commit_count(self) -> None:
        """The first amendment (ASSURANCE.md, found by fuzzing): v1 visits every commit an input claims, so a small
        input claiming 84 M commits runs unbounded; v1b refuses an input with more commits than bytes (E-7). The
        rotation v1 -> v1b is a resource hardening: on the fuzzer's input, under a budget of steps, v1 exhausts it
        and v1b refuses with its resource code; over the chain so far the two give the same output byte for byte."""
        inp = self._fuzz_counterexample()
        ev = self.repo.rules_change_refusal(V.H_LENS_KERNEL, V.H_LENS_KERNEL_V1B, inp, self.BUDGET)
        self.assertEqual((ev["old"].kind, ev["new"]), ("exhausted", V.RulesResult("refusal", code=-7)))
        honest = self._fuzz_counterexample(commits=2)  # its real count: both rules give the same output
        self.assertEqual(V.kernel_runner(V.H_LENS_KERNEL).run(honest), V.kernel_runner(V.H_LENS_KERNEL_V1B).run(honest))
        cx, _, _ = self._r2_03()
        v2_input = V.kernel_facts("cx", self.repo.chain_deltas(self.repo.commit_chain(cx[0])))[0]
        for rules, inputs in ((V.H_LENS_KERNEL, [honest, inp[:-1]]), (V.H_LENS_KERNEL_V1B, [honest, inp]),
                              (V.H_LENS_KERNEL_V2, [v2_input, v2_input[:-1]])):
            for x in inputs:
                try:
                    plain = V.RulesResult("output", output=V.kernel_runner(rules).run(x))
                except V.KernelRefusal as e:
                    plain = V.RulesResult("refusal", code=e.code)
                self.assertEqual(V.metered_runner(rules).run(x, self.BUDGET), plain, "metering changes no result")
        c1, s0 = self._core()
        cand, s1, d = self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)
        try:
            self.repo.admit_and_advance("core", cand, expected_old=c1)
        except V.VarsError as e:
            self.fail(f"the hardening v1 -> v1b was refused: {e}")
        a: dict[bytes, bytes] = {}
        self._commit("core", cand, s1, a, [self._axiom(a, "core/after", "after the hardening")])
        lens = self.repo.lens("core")
        self.assertEqual(lens["rules"], V.H_LENS_KERNEL_V1B)
        self.assertTrue(lens["active"][d.id] and lens["active"][s1.id])

    def test_63_the_bound_refuses_a_chain_of_empty_commits(self) -> None:
        """The gate admits a commit that adds nothing, so a chain can claim more commits than its input has bytes:
        v1 folds it, v1b and v2 refuse it (E-7), and the host's twin agrees with each (no TwinDivergence). v2's
        bound also limits what it reads of a v1 history: it reads a v1 history as v1 does up to it, and refuses one empty commit past it, and so does a
        v1 -> v2 change made there."""
        for rules in (V.H_LENS_KERNEL, V.H_LENS_KERNEL_V1B, V.H_LENS_KERNEL_V2):
            repo = V.GitVarsRepo(self.repo_path)
            a = {**V.STD_SCHEMA_ATOMS, rules: V.RULES_ATOMS[rules]}
            pol = self._pol(a, 1, [self.pk1])
            s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(a, V.atom_utf8("e/SCOPE")), self._put_atom(a, V.atom_utf8("e")),
                        slots=(pol, pol, rules))
            c0 = repo.build_candidate_commit("e", a, [*V.STD_SCHEMAS.values(), s0], [V.Seal.sign(self.sk1, s0.id, s0.id)],
                                             parent_commit=None)
            n = len(V.kernel_facts("e", repo.chain_deltas([c0]))[0])
            tree = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{c0}^{{tree}}"], capture_output=True,
                                  text=True, check=True).stdout.strip()
            script = "".join(f"commit refs/heads/empty\ncommitter t <t@t> 0 +0000\ndata 0\n"
                             f"{'from ' + c0 + chr(10) if i == 0 else ''}M 040000 {tree} \"\"\n\n" for i in range(n))
            subprocess.run(["git", "-C", str(self.repo_path), "fast-import", "--quiet", "--force"], input=script.encode(),
                           check=True)
            tip = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", "refs/heads/empty"], capture_output=True,
                                 text=True, check=True).stdout.strip()
            commits = repo.commit_chain(tip)
            self.assertEqual(len(commits), n + 1)
            if rules == V.H_LENS_KERNEL:
                repo._evaluate_commit_chain("e", commits)
                continue
            with self.assertRaisesRegex(V.VarsError, r"more commits than its rules input has bytes \[rules kernel E-7"):
                repo._evaluate_commit_chain("e", commits)
            repo._evaluate_commit_chain("e", commits[:-1])  # one commit fewer: within the bound

        # v2 carries the same bound (Codex PR #19 r1 F1): a v1 history is read by v2 as v1 reads it only while it has
        # no more commits than v2's input of it has bytes. Up to that point both outputs agree and the reproduce
        # evidence of a v1 -> v2 change is made; one empty commit more and v2 refuses (E-7), and so does the change
        repo = V.GitVarsRepo(self.repo_path)
        a = {**V.STD_SCHEMA_ATOMS}
        pol = self._pol(a, 1, [self.pk1])
        s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(a, V.atom_utf8("w/SCOPE")), self._put_atom(a, V.atom_utf8("w")),
                    slots=(pol, pol, V.H_LENS_KERNEL))
        c0 = repo.build_candidate_commit("w", a, [*V.STD_SCHEMAS.values(), s0], [V.Seal.sign(self.sk1, s0.id, s0.id)],
                                         parent_commit=None)
        repo.admit_and_advance("w", c0, expected_old=None)
        size = len(V.kernel_facts("w", repo.chain_deltas([c0]), V.H_LENS_KERNEL_V2)[0])
        tree = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{c0}^{{tree}}"], capture_output=True,
                              text=True, check=True).stdout.strip()
        script = "".join(f"commit refs/heads/v1-empty\ncommitter t <t@t> 0 +0000\ndata 0\n"
                         f"{'from ' + c0 + chr(10) if i == 0 else ''}M 040000 {tree} \"\"\n\n" for i in range(size))
        subprocess.run(["git", "-C", str(self.repo_path), "fast-import", "--quiet", "--force"], input=script.encode(),
                       check=True)
        tip = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", "refs/heads/v1-empty"], capture_output=True,
                             text=True, check=True).stdout.strip()
        chain = repo.commit_chain(tip)
        within = []
        for count in (size - 1, size, size + 1):
            deltas = repo.chain_deltas(chain[:count])
            as_v1 = V.kernel_runner(V.H_LENS_KERNEL).run(V.kernel_facts("w", deltas)[0])
            v2_input = V.kernel_facts("w", deltas, V.H_LENS_KERNEL_V2)[0]
            if count <= len(v2_input):
                self.assertEqual(V.kernel_runner(V.H_LENS_KERNEL_V2).run(v2_input), as_v1, f"{count} commits")
                repo.rules_change_basis("w", chain[count - 1], V.H_LENS_KERNEL, V.H_LENS_KERNEL_V2)
                within.append(count)
                continue
            with self.assertRaises(V.KernelRefusal) as refused:
                V.kernel_runner(V.H_LENS_KERNEL_V2).run(v2_input)
            self.assertEqual(refused.exception.code, -7, f"{count} commits: v2 refuses past its bound")
            with self.assertRaisesRegex(V.VarsError, "the new rules over the chain so far: rules kernel E-7"):
                repo.rules_change_basis("w", chain[count - 1], V.H_LENS_KERNEL, V.H_LENS_KERNEL_V2)
        self.assertEqual(within, [size - 1, size], "the bound falls exactly between the last two")

    def test_64_a_resource_hardening_needs_each_piece(self) -> None:
        """A hardening is refused when its reproduce or refutes digest is not the replay's, when the chain so far
        changes by a byte, when the new rules do not refuse the input with the named code within the budget, when
        that code is not a resource refusal of theirs, when the old rules finish within the budget, when the budget is
        over the gate's limit, when the input is no KIN1 atom, and across encodings."""
        inp = self._fuzz_counterexample()
        c1, s0 = self._core()
        V1B = V.H_LENS_KERNEL_V1B
        attempt = lambda **kw: self._change("hardening", "core", c1, s0, V1B, label="v1b", inp=inp, **kw)[0]  # noqa: E731
        self._gate_refuses(r"\(hardening\): the decision's reproduce digest", "core", attempt(override={"reproduce": bytes(32)}), c1)
        self._gate_refuses(r"\(hardening\): the decision's refutes digest", "core", attempt(override={"refutes": bytes(32)}), c1)
        self._gate_refuses(r"\(hardening\): the new rules do not refuse the input with E-8", "core", attempt(refusal=8), c1)
        self._gate_refuses(r"\(hardening\): the new rules do not refuse the input with E-7 within the budget \(they give "
                           r"exhausted\)", "core", attempt(budget=3), c1)
        self._gate_refuses("outside 0..", "core", attempt(budget=V.MAX_RULES_BUDGET + 1), c1)
        malformed = inp[:4] + struct.pack("<I", 1 << 30) + inp[8:]  # N over the input's length: both refuse E-1
        self._gate_refuses(r"\(hardening\): E-1 is not a resource refusal", "core",
                           self._change("hardening", "core", c1, s0, V1B, label="v1b", inp=malformed, refusal=1)[0], c1)
        over = self._fuzz_counterexample(commits=len(inp) + 1)  # just over the bound: v1 finishes at once
        self._gate_refuses(r"\(hardening\): the old rules give output within the budget, so there is nothing to harden",
                           "core", self._change("hardening", "core", c1, s0, V1B, label="v1b", inp=over)[0], c1)
        V.validate_atom(V.atom_kin1(bytes(V.MAX_KIN1_BYTES)))  # at most 1 MiB: the bound itself is admitted
        with self.assertRaisesRegex(V.VarsError, "KIN1 rules input over 1 MiB"):
            V.validate_atom(V.atom_kin1(bytes(V.MAX_KIN1_BYTES + 1)))
        self._gate_refuses("is not a kin1 atom", "core",
                           attempt(override={"input": lambda put: put(V.atom_utf8("not an input"))}), c1)
        self._gate_refuses("a hardening change keeps the input encoding", "core",
                           self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V2, label="v2", inp=inp)[0], c1)
        real = self.repo.rules_output

        def one_byte_more(scope, tip, rules):
            out, read = real(scope, tip, rules)
            return (out + b"\x00" if rules == V1B else out), read

        self.repo.rules_output = one_byte_more
        try:
            self._gate_refuses(r"\(hardening\): the new rules do not give the old rules' output over the chain so far, "
                               "byte for byte", "core", attempt(), c1)
        finally:
            del self.repo.rules_output
        need = "exactly one rules-change decision"
        for drop in ("input", "budget", "refusal", "refutes", "reproduce"):
            fields = [f for f in V.REFUSAL_CHANGE_FIELDS if f.split(":")[0] != drop]
            self._gate_refuses(need, "core", attempt(fields=fields), c1)
        self._gate_refuses("comes only with the rotation", "core", attempt(rotate=False), c1)
        self.repo.admit_and_advance("core", attempt(), expected_old=c1)

    def test_65_a_validation_tightening(self) -> None:
        """A tightening: the new rules refuse, with a refusal that is not a resource one, an input the old rules
        give an output for. A stand-in host reads v1b's E-7 as no resource refusal; then the input just over the
        bound is a tightening, the fuzzer's input is none (v1 exhausts the budget there), and real v1b is refused as
        a tightening (E-7 is its resource refusal: that is a hardening)."""
        over = self._fuzz_counterexample(commits=len(self._fuzz_counterexample()) + 1)
        c1, s0 = self._core()
        V1B = V.H_LENS_KERNEL_V1B
        self._gate_refuses(r"\(tightening\): E-7 is a resource refusal: that is a hardening", "core",
                           self._change("tightening", "core", c1, s0, V1B, label="t", inp=over)[0], c1)
        self._register_rules(V1B, V.Rules(V.RULES[V1B].path, "v1"), V.KERNEL1B_ATOM)
        self._gate_refuses(r"\(tightening\): the old rules give exhausted, not an output", "core",
                           self._change("tightening", "core", c1, s0, V1B, label="t", inp=self._fuzz_counterexample())[0], c1)
        self.repo.admit_and_advance("core", self._change("tightening", "core", c1, s0, V1B, label="t", inp=over)[0],
                                    expected_old=c1)

    def test_66_an_implementation_equivalent_change(self) -> None:
        """Other bytes, the same output over the chain so far byte for byte, no counterexample: admitted. Refused
        with another reproduce digest, an output differing by a byte, or across encodings."""
        c1, s0 = self._core()
        eq = self._equivalent_v1()
        self.assertNotEqual(eq, V.H_LENS_KERNEL)
        attempt = lambda **kw: self._change("equivalent", "core", c1, s0, eq, label="eq", **kw)[0]  # noqa: E731
        self._gate_refuses(r"\(equivalent\): the decision's reproduce digest", "core", attempt(override={"reproduce": bytes(32)}), c1)
        self._gate_refuses("an equivalent change keeps the input encoding", "core",
                           self._change("equivalent", "core", c1, s0, V.H_LENS_KERNEL_V2, label="v2")[0], c1)
        real = self.repo.rules_output

        def one_byte_more(scope, tip, rules):
            out, read = real(scope, tip, rules)
            return (out + b"\x00" if rules == eq else out), read

        self.repo.rules_output = one_byte_more
        try:
            self._gate_refuses(r"\(equivalent\): the new rules do not give the old rules' output", "core", attempt(), c1)
        finally:
            del self.repo.rules_output
        cand = attempt()
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        self.assertEqual(V.GitVarsRepo(self.repo_path).rules_output("core", cand, eq)[0],
                         V.GitVarsRepo(self.repo_path).rules_output("core", cand, V.H_LENS_KERNEL)[0])

    def test_67_earlier_counterexamples_stay_decided(self) -> None:
        """(d): a later rules change must keep every earlier one. After the hardening v1 -> v1b, an "equivalent"
        change back to v1 (the same output over the chain) is refused: v1 exhausts the budget on the hardening's input
        again; v1b -> v2 is refused before (d) (test 68), and (d) alone refuses it too: v2 cannot read that input. After the correction v1 -> v2, an equivalent
        v2' is admitted only while it still gives the correction's counterexample its verdict."""
        inp = self._fuzz_counterexample()
        cx, c1b, t0 = self._rules_change_fixture_on("q")
        c1, s0 = self._core()
        cand, s1, _ = self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        self._gate_refuses(r"\(d\): the earlier rules change [0-9a-f]{12} is undone: the new rules no longer refuse its "
                           r"input within its budget \(they give exhausted; it was refused with E-7\)", "core",
                           self._change("equivalent", "core", cand, s1, V.H_LENS_KERNEL, label="back")[0], cand)
        # v1b -> v2 is refused before (d) (test 68: v2 reads v1b-born cells by type, which loses their v1 references);
        # (d) would refuse it second, since v2 cannot read the hardening's v1-encoded input and no carrier exists
        self._gate_refuses("v2 reads as v1 only the cells born under H_LENS_KERNEL", "core",
                           self._change_rules("core", cand, s1, V.H_LENS_KERNEL_V2, [self.sk1], cx)[0], cand)
        with self.assertRaisesRegex(V.VarsError, r"\(d\): the earlier rules change [0-9a-f]{12}: its input is in the v1 "
                                                 "encoding and the new rules read v2; no carrier between them exists"):
            self.repo._check_earlier_changes("core", self.repo.commit_chain(cand), V.H_LENS_KERNEL_V2, b"")

        cand2, t1, _ = self._change_rules("q", c1b, t0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("q", cand2, expected_old=c1b)
        v2b = V.KERNEL2_ATOM + b"\x00\x0b\x05minds" + b"same!"
        path = Path(self.tmp.name) / "lens2-equivalent.wasm"
        path.write_bytes(v2b)
        h2 = V.sha256(v2b)
        self._register_rules(h2, V.Rules(path, "v2"), v2b)
        real = self.repo.rules_output
        x = real("cx", cx[0], V.H_LENS_KERNEL_V2)[1]["order"][cx[1]]

        def gives_the_old_verdict(scope, tip, rules):
            out, read = real(scope, tip, rules)
            if scope == "cx" and rules == h2:
                read = {**read, "status": {**read["status"], x: read["status"][x] | 1}}
            return out, read

        self.repo.rules_output = gives_the_old_verdict
        try:
            self._gate_refuses(r"\(d\): the earlier rules change [0-9a-f]{12} is undone: the new rules no longer give its "
                               "counterexample's verdict", "q", self._change("equivalent", "q", cand2, t1, h2, label="v2b")[0],
                               cand2)
        finally:
            del self.repo.rules_output
        self.repo.admit_and_advance("q", self._change("equivalent", "q", cand2, t1, h2, label="v2b")[0], expected_old=cand2)

    def _rules_change_fixture_on(self, scope: str) -> tuple[tuple[str, int], str, V.Cell]:
        cx, _, _ = self._r2_03()
        c0, s0, _ = self._bootstrap_genesis(scope)
        a: dict[bytes, bytes] = {}
        return cx, self._commit(scope, c0, s0, a, [self._axiom(a, f"{scope}/fact", "a fact")]), s0

    def test_68_no_rotation_from_v2_to_rules_that_read_as_v1(self) -> None:
        """v1b reads references as v1 does, so it cannot read a v2 epoch: v2 -> v1b is refused, whatever the class
        (the v2 kernel's E-25 covers only v1 itself); and v1b -> v2 is refused, since v2 reads as v1 only the cells
        born under H_LENS_KERNEL."""
        cx, c1, s0 = self._rules_change_fixture()
        cand, s1, _ = self._change_rules("core", c1, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        self._gate_refuses("cannot read a v2 epoch", "core",
                           self._change("hardening", "core", cand, s1, V.H_LENS_KERNEL_V1B, label="v1b",
                                        inp=self._fuzz_counterexample())[0], cand)
        # Codex review r1 F1: nor the other way. v2 reads as v1 only cells born under H_LENS_KERNEL, so a v1b-born
        # digest would stop carrying acceptance; a chain with a v1b epoch (here its genesis) does not rotate to v2
        a = {**V.STD_SCHEMA_ATOMS, V.H_LENS_KERNEL_V1B: V.KERNEL1B_ATOM}
        pol = self._pol(a, 1, [self.pk1])
        b0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(a, V.atom_utf8("b/SCOPE")), self._put_atom(a, V.atom_utf8("b")),
                    slots=(pol, pol, V.H_LENS_KERNEL_V1B))
        g = self.repo.build_candidate_commit("b", a, [*V.STD_SCHEMAS.values(), b0], [V.Seal.sign(self.sk1, b0.id, b0.id)],
                                             parent_commit=None)
        self.repo.admit_and_advance("b", g, expected_old=None)
        self._gate_refuses("v2 reads as v1 only the cells born under H_LENS_KERNEL", "b",
                           self._change_rules("b", g, b0, V.H_LENS_KERNEL_V2, [self.sk1], cx)[0], g)


    def test_69_a_fresh_clone_replays_a_past_rules_change(self) -> None:
        """Codex §4.5: a counterexample named by commit id is no edge Git follows. The gate writes
        refs/vars/evidence/<scope>/<decision> with the rotation, in one transaction; a fresh clone that fetches only
        refs/vars/heads/core and refs/vars/evidence/* replays the change after the author's helper refs are deleted;
        without the evidence ref, after gc, the replay reports missing evidence, which is not a refutation. The
        evidence manifest names each change's needs; a hardening's input travels in the chain itself."""
        mc = self._minds_chain()
        cx, c1, s0 = self._rules_change_fixture()
        cand, s1, d = self._change_rules("core", c1, s0, V.H_LENS_KERNEL_V2, [self.sk1], cx)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        ref = f"refs/vars/evidence/core/{d.id.hex()}/{cx[0]}"
        git = lambda repo, *a: subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True,  # noqa: E731
                                              check=True).stdout.strip()
        got = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", "--verify", "--quiet", ref], capture_output=True,
                             text=True).stdout.strip()
        self.assertEqual(got, cx[0], "the rotation wrote the evidence ref")
        man = mc.evidence(self.repo_path, "core")
        self.assertEqual([(c["decision"], c["class"], c["counterexample"], c["needs"]) for c in man["changes"]],
                         [(d.id.hex(), "correction", {"scope": "cx", "commit": cx[0]},
                           [{"scope": "cx", "commit": cx[0], "ref": ref}])])
        self.assertEqual(man["changes"][0]["in_chain"], sorted([V.H_LENS_KERNEL.hex(), V.H_LENS_KERNEL_V2.hex()]))
        git(self.repo_path, "update-ref", "-d", "refs/vars/heads/cx")  # the author's helper ref
        git(self.repo_path, "reflog", "expire", "--expire=now", "--all")
        git(self.repo_path, "gc", "--quiet", "--prune=now")

        fresh = Path(self.tmp.name) / "fresh"
        git(Path(self.tmp.name), "init", "-q", str(fresh))
        git(fresh, "fetch", "-q", "--no-tags", str(self.repo_path),
            "refs/vars/heads/core:refs/vars/heads/core", "+refs/vars/evidence/*:refs/vars/evidence/*")
        self.assertEqual(git(fresh, "for-each-ref", "--format=%(refname)").split(), sorted([ref, "refs/vars/heads/core"]))
        self.assertEqual(mc.evidence(fresh, "core"), man)
        self.assertEqual(mc.replay_changes(fresh, "core"), [(d.id.hex(), "REPLAYED")])
        V.GitVarsRepo(fresh).check_chain("core", cand)

        git(fresh, "update-ref", "-d", ref)
        git(fresh, "reflog", "expire", "--expire=now", "--all")
        git(fresh, "gc", "--quiet", "--prune=now")
        self._missing(f"counterexample {cx[0]} is not in this repository", fresh, cand)
        (dec, result), = mc.replay_changes(fresh, "core")
        self.assertTrue(result.startswith("EVIDENCE MISSING:"), result)
        # the counterexample commit is here but not all its history: a shallow fetch, or a lost object
        git(fresh, "fetch", "-q", "--no-tags", "--depth=1", str(self.repo_path), f"+{ref}:{ref}")
        self.assertEqual(git(fresh, "rev-parse", "--is-shallow-repository"), "true")
        self._missing("with its history", fresh, cand)
        loose = Path(self.tmp.name) / "loose"
        git(Path(self.tmp.name), "init", "-q", str(loose))
        git(loose, "-c", "fetch.unpackLimit=1000000", "fetch", "-q", "--no-tags", str(self.repo_path),
            "refs/vars/heads/core:refs/vars/heads/core", f"+{ref}:{ref}")
        cx_genesis = git(loose, "rev-list", "--max-parents=0", cx[0])
        (loose / ".git" / "objects" / cx_genesis[:2] / cx_genesis[2:]).unlink()
        self._missing("with its history", loose, cand)

        # a hardening needs no ref: its input is a KIN1 atom of the rotation commit
        inp = self._fuzz_counterexample()
        h0, t0, _ = self._bootstrap_genesis("h")
        hc, _, hd = self._change("hardening", "h", h0, t0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)
        self.repo.admit_and_advance("h", hc, expected_old=h0)
        item, = mc.evidence(self.repo_path, "h")["changes"]
        self.assertEqual(item["input"], {"atom": V.sha256(V.atom_kin1(inp)).hex(), "bytes": len(inp)})
        fresh_h = Path(self.tmp.name) / "fresh-h"
        git(Path(self.tmp.name), "init", "-q", str(fresh_h))
        git(fresh_h, "fetch", "-q", "--no-tags", str(self.repo_path), "refs/vars/heads/h:refs/vars/heads/h")
        self.assertEqual(mc.replay_changes(fresh_h, "h"), [(hd.id.hex(), "REPLAYED")])

    def _missing(self, regex: str, repo: Path, tip: str) -> None:
        """Replaying the chain up to `tip` in `repo` reports missing evidence, not a refusal of what it replays."""
        try:
            V.GitVarsRepo(repo).check_chain("core", tip)
        except V.VarsError as e:
            self.assertIsInstance(e, V.EvidenceMissing, f"missing evidence reported as a refusal: {e}")
            self.assertRegex(str(e), regex)
        else:
            self.fail("the replay ran without its evidence")

    def test_70_a_rotation_is_recorded_only_after_its_shadow_replay(self) -> None:
        """tools/minds_chain.py: `shadow` replays every historical tip under its epoch's rules and the new rules and
        lists every difference (commit, cell, bit, old, new); `change-rules` records a rotation only with a manifest
        equal to that replay now, refuses a hardening or an equivalent change whose manifest lists a difference, and
        records one that changes history only with --accept <digest>. v1 -> v1b leaves the release chain as it was."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        repo = V.GitVarsRepo(self.repo_path)
        tips = repo.commit_chain(repo.ref_commit("minds"))
        man = mc.shadow(self.repo_path, V.H_LENS_KERNEL_V1B)
        self.assertEqual((man["tips"], man["differences"]), (len(tips), []))
        self.assertEqual(mc.shadow(self.repo_path, V.H_LENS_KERNEL_V2)["differences"], [])
        real = repo.rules_output.__func__
        flip_at = tips[1]
        fake = {}

        def flips(self_, scope, tip, rules):
            out, read = real(self_, scope, tip, rules)
            if tip == flip_at and rules == fake.get("rules"):
                cid = sorted(read["status"])[0]
                read = {**read, "status": {**read["status"], cid: read["status"][cid] ^ 0x08}}
                fake["cell"] = cid
            return out, read

        inp = self._fuzz_counterexample()
        kw = {"input": inp, "budget": self.BUDGET, "refusal": 7}
        V.GitVarsRepo.rules_output = flips
        try:
            fake["rules"] = V.H_LENS_KERNEL_V1B
            bad = mc.shadow(self.repo_path, V.H_LENS_KERNEL_V1B)
            self.assertEqual(bad["differences"], [{"commit": flip_at, "cell": fake["cell"].hex(), "bit": "retired",
                                                   "old": 0, "new": 1}])
            with self.assertRaisesRegex(V.VarsError, "a hardening change must leave every historical tip"):
                mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B, bad, **kw)
            fake["rules"] = None
        finally:
            V.GitVarsRepo.rules_output = real
        # a change of history: a correction (or a tightening) is recorded only with the manifest's digest named;
        # an equivalent change never
        cx, _, _ = self._r2_03()
        eq = self._equivalent_v1()
        cxkw = {"counterexample_scope": "cx", "counterexample": cx[0], "cell": cx[1], "status": 0, "right": 0}
        V.GitVarsRepo.rules_output = flips
        try:
            fake["rules"] = eq
            with self.assertRaisesRegex(V.VarsError, "an equivalent change must leave every historical tip"):
                mc.change_rules(self.repo_path, sk, "equivalent", eq, mc.shadow(self.repo_path, eq))
            fake["rules"] = V.H_LENS_KERNEL_V2
            diff = mc.shadow(self.repo_path, V.H_LENS_KERNEL_V2)
            self.assertEqual(len(diff["differences"]), 1)
            for accept in (None, "0" * 64):
                with self.assertRaisesRegex(V.VarsError, "record the change only with --accept <its digest>"):
                    mc.change_rules(self.repo_path, sk, "correction", V.H_LENS_KERNEL_V2, diff, accept, **cxkw)
            self.assertEqual(repo.ref_commit("minds"), tips[-1], "nothing was recorded")
            accepted = Path(self.tmp.name) / "accepted"
            subprocess.run(["git", "clone", "-q", "--mirror", str(self.repo_path), str(accepted)], check=True)
            subprocess.run(["git", "-C", str(accepted), "fetch", "-q", str(self.repo_path), "+refs/vars/*:refs/vars/*"],
                           check=True)
            try:
                mc.change_rules(accepted, sk, "correction", V.H_LENS_KERNEL_V2, mc.shadow(accepted, V.H_LENS_KERNEL_V2),
                                diff["digest"], **cxkw)
            except V.VarsError as e:
                self.fail(f"a correction with its shadow digest accepted was refused: {e}")
            fake["rules"] = None
        finally:
            V.GitVarsRepo.rules_output = real
        # Codex review r2 F2: a writer between the shadow replay and the rotation; the rotation is pinned to the
        # manifest's tip and refused
        shadow_now = mc.shadow

        def then_a_writer(repo_dir, new_rules, scope="minds"):
            got = shadow_now(repo_dir, new_rules, scope)
            w = V.GitVarsRepo(repo_dir)
            tip = w.ref_commit("minds")
            a: dict[bytes, bytes] = {}
            ax = self._axiom(a, "minds/interloper", "written after the shadow replay")
            c = w.build_candidate_commit("minds", a, [ax], [V.Seal.sign(sk, ax.id, mc.governing_scope(w))], parent_commit=tip)
            w.admit_and_advance("minds", c, expected_old=tip)
            return got

        mc.shadow = then_a_writer
        try:
            raced = mc.shadow(self.repo_path, V.H_LENS_KERNEL_V1B)
        finally:
            mc.shadow = shadow_now
        with self.assertRaisesRegex(V.VarsError, "the chain moved after its shadow replay|is not this chain's replay"):
            mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B, raced, **kw)
        real_shadow, mc.shadow = mc.shadow, lambda repo_dir, new_rules, scope="minds": raced  # validation passes ...
        try:
            with self.assertRaisesRegex(V.VarsError, "the chain moved after its shadow replay"):  # ... the pin does not
                mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B, raced, **kw)
        finally:
            mc.shadow = real_shadow
        tips = repo.commit_chain(repo.ref_commit("minds"))
        man = mc.shadow(self.repo_path, V.H_LENS_KERNEL_V1B)
        tampered = {**man, "tips": man["tips"] - 1}
        with self.assertRaisesRegex(V.VarsError, "is not this chain's replay"):
            mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B, tampered, **kw)
        with self.assertRaisesRegex(V.VarsError, "is not this chain's replay"):  # a manifest of other rules
            mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B,
                            {**mc.shadow(self.repo_path, V.H_LENS_KERNEL_V2), "new_rules": V.H_LENS_KERNEL_V1B.hex()}, **kw)
        self.assertEqual(repo.ref_commit("minds"), tips[-1], "nothing was recorded")
        mc.change_rules(self.repo_path, sk, "hardening", V.H_LENS_KERNEL_V1B, man, **kw)
        self.assertEqual(mc.governing_rules(V.GitVarsRepo(self.repo_path)), V.H_LENS_KERNEL_V1B)
        _, r3 = mc.release(self.repo_path, sk, "c" * 40, ["x OK"])
        self.assertEqual(mc.replay_changes(self.repo_path), [(mc.evidence(self.repo_path)["changes"][0]["decision"],
                                                              "REPLAYED")])


    def test_71_a_trap_is_a_fault_not_exhaustion(self) -> None:
        """Codex review r1 F3: a module that traps gives a fault while steps are left and exhaustion when none are;
        neither is read as the other. A hardening whose old rules trap on the input is admitted (a crash made a
        controlled refusal; the trap at the gate is a stand-in, r2 F5)."""
        def sec(sid: int, body: bytes) -> bytes:
            return bytes([sid, len(body)]) + body
        # types: ()->(), (i32)->i32, (i32,i32)->i32; reset, alloc (1024), run (unreachable); one mutable global
        trap = (b"\x00asm\x01\x00\x00\x00"
                + sec(1, b"\x03\x60\x00\x00\x60\x01\x7f\x01\x7f\x60\x02\x7f\x7f\x01\x7f")
                + sec(3, b"\x03\x00\x01\x02") + sec(5, b"\x01\x00\x01") + sec(6, b"\x01\x7f\x01\x41\x00\x0b")
                + sec(7, b"\x04\x06memory\x02\x00\x05reset\x00\x00\x05alloc\x00\x01\x03run\x00\x02")
                + sec(10, b"\x03\x02\x00\x0b\x05\x00\x41\x80\x08\x0b\x03\x00\x00\x0b"))
        path = Path(self.tmp.name) / "trap.wasm"
        path.write_bytes(trap)
        h = V.sha256(trap)
        self._register_rules(h, V.Rules(path, "v1"), trap)
        self.assertEqual(V.metered_runner(h).run(b"any input", self.BUDGET), V.RulesResult("fault"))
        self.assertEqual(V.metered_runner(h).run(b"any input", 0), V.RulesResult("exhausted"))
        self.assertEqual(V.metered_runner(h).run(b"any input", self.BUDGET), V.RulesResult("fault"), "and again")
        inp = self._fuzz_counterexample()
        ev = self.repo.rules_change_refusal(h, V.H_LENS_KERNEL_V1B, inp, self.BUDGET)
        self.assertEqual((ev["old"], ev["new"]), (V.RulesResult("fault"), V.RulesResult("refusal", code=-7)))
        # the gate: a module that traps on everything cannot reproduce a chain, so a stand-in gives v1's old result on
        # the fuzzer's input as a fault (the old rules crash there), real v1b's new one: the hardening is admitted
        real = self.repo.rules_change_refusal

        def old_traps(old, new, kernel_input, budget):
            got = real(old, new, kernel_input, budget)
            o = V.RulesResult("fault")
            return {**got, "old": o, "refutes": V.sha256(V.sha256(o.encode()) + V.sha256(got["new"].encode()))}

        self.repo.rules_change_refusal = old_traps
        try:
            c1, s0 = self._core()
            cand = self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)[0]
            try:
                self.repo.admit_and_advance("core", cand, expected_old=c1)
            except V.VarsError as e:
                self.fail(f"a hardening whose old rules trap was refused: {e}")
        finally:
            del self.repo.rules_change_refusal

    def _r2_03_on(self, scope: str, parent: str, base: V.Cell) -> tuple[str, V.Cell]:
        """Codex R2-03 appended to `scope`'s chain in a v2 epoch: an accepted foreign cell Y holds as a `digest` the id
        of a cell X born after it. Returns the tip and X."""
        b: dict[bytes, bytes] = {}
        put = lambda raw: self._put_atom(b, raw)  # noqa: E731
        ppol = self._pol(b, 1, [self.pk_peer])
        sp = V.Cell(V.H_SCHEMA["scope"], put(V.atom_utf8("peerB/SCOPE")), put(V.atom_utf8("peerB")),
                    slots=(ppol, ppol, V.H_LENS_KERNEL))
        opaque = V.Cell(V.H_META_SCHEMA, put(V.atom_utf8(f"{scope}/opaque")), V.H_EMPTY,
                        slots=(put(V.atom_utf8("value:digest")),))
        xa: dict[bytes, bytes] = {}
        x = self._axiom(xa, "peerB/x", "born after the digest that names it")
        y = V.Cell(opaque.id, put(V.atom_utf8("peerB/y")), put(V.atom_utf8("y")), slots=(x.id,))
        acc = V.Cell(V.H_SCHEMA["acceptance"], put(V.atom_utf8(f"{scope}/accept.y")), y.id,
                     slots=(put(V.atom_utf8("peerB")), sp.id))
        c1 = self.repo.build_candidate_commit(scope, b, [sp, opaque, y, acc], [
            V.Seal.sign(self.sk_peer, sp.id, sp.id), V.Seal.sign(self.sk1, opaque.id, base.id),
            V.Seal.sign(self.sk_peer, y.id, sp.id), V.Seal.sign(self.sk1, acc.id, base.id)], parent_commit=parent)
        self.repo.admit_and_advance(scope, c1, expected_old=parent)
        c2 = self.repo.build_candidate_commit(scope, xa, [x], [V.Seal.sign(self.sk_peer, x.id, sp.id)], parent_commit=c1)
        self.repo.admit_and_advance(scope, c2, expected_old=c1)
        return c2, x

    def test_72_nested_evidence_travels(self) -> None:
        """Codex review r1 F2: a counterexample chain may carry its own correction, whose counterexample its replay
        needs. The gate writes evidence refs for the whole closure, so a fresh clone that fetched only the scope's
        ref and refs/vars/evidence/* replays the change after every helper ref is deleted and gc'd."""
        mc = self._minds_chain()
        leaf, _, _ = self._r2_03()
        q0, t0, _ = self._bootstrap_genesis("q", acc_threshold=1)
        qr, t1, _ = self._change_rules("q", q0, t0, V.H_LENS_KERNEL_V2, [self.sk1], leaf)
        self.repo.admit_and_advance("q", qr, expected_old=q0)
        qt, x = self._r2_03_on("q", qr, t1)
        order = self.repo.rules_output("q", qt, V.H_LENS_KERNEL_V2)[1]["order"]
        c1, s0 = self._core()
        cand, _, d = self._change_rules("core", c1, s0, V.H_LENS_KERNEL_V2, [self.sk1], (qt, order.index(x.id)),
                                        cx_scope="q")
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        git = lambda repo, *a: subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True,  # noqa: E731
                                              check=True).stdout.strip()
        refs = sorted(git(self.repo_path, "for-each-ref", "--format=%(refname)", f"refs/vars/evidence/core/{d.id.hex()}").split())
        self.assertEqual(refs, sorted(f"refs/vars/evidence/core/{d.id.hex()}/{c}" for c in (qt, leaf[0])),
                         "the counterexample and the one its own correction names")
        item, = mc.evidence(self.repo_path, "core")["changes"]
        self.assertEqual([(n["scope"], n["commit"]) for n in item["needs"]], [("q", qt), ("cx", leaf[0])])
        for ref in git(self.repo_path, "for-each-ref", "--format=%(refname)").split():
            if ref != "refs/vars/heads/core" and not ref.startswith("refs/vars/evidence/core/"):
                git(self.repo_path, "update-ref", "-d", ref)  # every helper: other heads, q's own evidence refs
        git(self.repo_path, "reflog", "expire", "--expire=now", "--all")
        git(self.repo_path, "gc", "--quiet", "--prune=now")
        fresh = Path(self.tmp.name) / "fresh-nested"
        git(Path(self.tmp.name), "init", "-q", str(fresh))
        git(fresh, "fetch", "-q", "--no-tags", str(self.repo_path),
            "refs/vars/heads/core:refs/vars/heads/core", "+refs/vars/evidence/*:refs/vars/evidence/*")
        self.assertEqual(mc.replay_changes(fresh, "core"), [(d.id.hex(), "REPLAYED")])


    def test_73_change_rules_returns_to_earlier_rules(self) -> None:
        """Codex review r2 F1: each rotation's decision is named by its basis, so `change-rules` can return to rules
        the chain used before (v1 -> v1' -> v1 -> v1', all equivalent), and a fresh gate replays the chain."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        eq = self._equivalent_v1()
        for rules in (eq, V.H_LENS_KERNEL, eq):
            try:
                mc.change_rules(self.repo_path, sk, "equivalent", rules, mc.shadow(self.repo_path, rules))
            except V.VarsError as e:
                self.fail(f"the equivalent rotation to {rules.hex()[:12]} was refused: {e}")
            self.assertEqual(mc.governing_rules(V.GitVarsRepo(self.repo_path)), rules)
        V.GitVarsRepo(self.repo_path).check_chain("minds", V.GitVarsRepo(self.repo_path).ref_commit("minds"))
        self.assertEqual([r for _, r in mc.replay_changes(self.repo_path)], ["REPLAYED"] * 3)


    def test_74_a_metered_run_does_not_depend_on_earlier_runs(self) -> None:
        """Second review of PR #2, P1: an exhausted or trapping run aborts mid-function, so a reused instance keeps
        whatever it changed (its stack pointer among them); after enough aborts an honest input gave a fault, and a
        gate in the same process refused an admitted hardening. Every metered run now starts from a fresh instance:
        after aborts at many points, on every rules module, a run equals the first, and the admitted rotation replays
        in the same process."""
        inp = self._fuzz_counterexample()
        honest = self._fuzz_counterexample(commits=2)
        c1, s0 = self._core()
        cand = self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)[0]
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        cx, _, _ = self._r2_03()
        v2_input = V.kernel_facts("cx", self.repo.chain_deltas(self.repo.commit_chain(cx[0])))[0]
        for rules, x in ((V.H_LENS_KERNEL, honest), (V.H_LENS_KERNEL_V1B, honest), (V.H_LENS_KERNEL_V2, v2_input)):
            runner = V.metered_runner(rules)
            first = runner.run(x, self.BUDGET)
            self.assertEqual(first.kind, "output")
            for i in range(1500):
                self.assertEqual(runner.run(x, 32 + i % 97).kind, "exhausted")
            self.assertEqual(runner.run(x, self.BUDGET), first, f"{rules.hex()[:12]}: a run after 1500 aborts differs")
        try:
            V.GitVarsRepo(self.repo_path).check_chain("core", cand)
        except V.VarsError as e:
            self.fail(f"after aborted runs, a gate in the same process refuses the admitted hardening: {e}")

    def _cycle_fixture(self, atoms: dict[bytes, bytes]) -> tuple[bytes, V.Cell, bytes]:
        """`M M` under the rich profile (`ski+Y+M+W`): the input thunk is forced (3 ATP), then `M M -> M M` costs 2
        and returns to the same state. Returns the computation id, its computation cell and the entry state id."""
        app = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=SR.M_H, right=SR.M_H)
        h_app = self._put_atom(atoms, app)
        h_env = self._put_atom(atoms, V.atom_environment([h_app]))
        comp_id = self._put_atom(atoms, V.atom_computation_root(h_app, h_env, SR.RICH_RUNTIME_ID,
                                                                SR.RICH_COST_MODEL_ID))
        env = SR.Environment([h_app], {h_app: app})
        doc, i, sb = SR.start(comp_id.hex(), h_app)
        entry = SR.advance(doc, i, sb, env, 3, runtime=SR.RICH_RUNTIME_ID)
        self.assertEqual((entry.outcome, entry.checkpoint["spent_total"]), (SR.PAUSED, 3))
        comp = V.Cell(h_schema=V.H_SCHEMA["computation"], h_slot_name=self._put_atom(atoms, V.atom_utf8("core/comp.mm")),
                      h_payload=comp_id)
        return comp_id, comp, self._put_atom(atoms, entry.state_bytes)

    def _cycle_witness(self, atoms: dict[bytes, bytes], name: str, comp: V.Cell, entry: bytes, spent: int,
                       actions: int, cost: int) -> V.Cell:
        u = lambda n: self._put_atom(atoms, V.atom_u64(n))
        return V.Cell(h_schema=V.H_SCHEMA["cycle_witness"], h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
                      h_payload=entry, h_relies=self._hv(atoms, [comp.id]),
                      slots=(comp.h_payload, u(spent), u(actions), u(cost)))

    def _cycle_contract(self, atoms: dict[bytes, bytes], name: str, comp: V.Cell, expected: bytes,
                        witness: V.Cell) -> tuple[V.Cell, V.Cell]:
        k = V.Cell(h_schema=V.H_SCHEMA["contract"], h_slot_name=self._put_atom(atoms, V.atom_utf8(name)),
                   h_payload=self._put_atom(atoms, V.atom_utf8(f"{name} never reaches a normal form")),
                   h_relies=self._hv(atoms, [comp.id]), slots=(V.H_PROVISIONAL, comp.h_payload, expected, V.H_EMPTY))
        w = V.Cell(h_schema=V.H_SCHEMA["verdict"], h_slot_name=self._put_atom(atoms, V.atom_utf8(f"{name}.verdict")),
                   h_payload=k.id, h_relies=self._hv(atoms, [witness.id]), h_attests=self._hv(atoms, [k.id]),
                   slots=(witness.id, V.H_REPLAYED, self._put_atom(atoms, V.atom_utf8(SR.VERIFIER_ID))))
        return k, w

    def test_75_a_cycle_witness_is_checked_by_verify_cycle(self) -> None:
        """§3 check 4 and §4.2 Pass 3, `H_CYCLE_PROVEN`: the gate admits a cycle witness only if
        `sigma_resume.verify_cycle` proves it, admits one whose period exceeds the host ceiling as `NOT_ASSESSED`, and
        Pass 3 counts a witness only for a contract of its own computation expecting `H_CYCLE_PROVEN`, and never a
        `NOT_ASSESSED` one. What `CYCLE_PROVEN` establishes is proved in proofs/Vars1/Cycle.lean; the property suite
        compares `verify_cycle` with the compiled model (I12)."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=2)
        atoms: dict[bytes, bytes] = {}
        comp_id, comp, entry = self._cycle_fixture(atoms)
        sign = lambda cells: [V.Seal.sign(self.sk1, c.id, s0.id) for c in cells]
        c1 = self._admit(atoms, [comp], sign([comp]), c0)

        # False witnesses are refused at the gate, each by the check that catches it.
        for name, spent, actions, cost, wrong_entry, why in (
                ("core/cw.cost", 3, 1, 3, False, "replay failed: INVALID_CYCLE_WITNESS: the period costs 2, not 3"),
                ("core/cw.actions", 3, 2, 2, False, "replay failed: INVALID_CYCLE_WITNESS: the period stops after 1 actions (PAUSED)"),
                ("core/cw.spent", 2, 1, 2, False, "replay failed: PREFIX_MISMATCH"),
                ("core/cw.entry", 3, 1, 2, True, "replay failed: PREFIX_MISMATCH: the entry is not the state"),
                ("core/cw.zero", 3, 0, 2, False, "CYCLE_WITNESS requires actions >= 1 and cost >= actions"),
                ("core/cw.cheap", 3, 3, 2, False, "CYCLE_WITNESS requires actions >= 1 and cost >= actions")):
            bad = self._cycle_witness(atoms, name, comp, comp_id if wrong_entry else entry, spent, actions, cost)
            cand = self.repo.build_candidate_commit("core", atoms, [bad], sign([bad]), parent_commit=c1)
            with self.assertRaisesRegex(V.VarsError, re.escape(why)):
                self.repo.admit_and_advance("core", cand, expected_old=c1)

        # The true witness, a NOT_ASSESSED one (period above the 10^7 ceiling), and contracts over them.
        cw = self._cycle_witness(atoms, "core/cw.mm", comp, entry, 3, 1, 2)
        big = self._cycle_witness(atoms, "core/cw.big", comp, entry, 3, 1, 10_000_001)
        far = self._cycle_witness(atoms, "core/cw.far", comp, entry, 10_000_001, 1, 2)  # entry above the ceiling
        all_atoms = {**V.STD_SCHEMA_ATOMS, **atoms}
        try:
            self.assertEqual(V.verify_cycle_witness_replay(cw, all_atoms, gate_mode=True), "CYCLE_PROVEN")
            self.assertEqual(V.verify_cycle_witness_replay(cw, all_atoms, gate_mode=False), "CYCLE_PROVEN")
            self.assertEqual(V.verify_cycle_witness_replay(big, all_atoms, gate_mode=True), "NOT_ASSESSED")
        except V.VarsError as e:
            self.fail(f"a true witness, or one above the host ceiling, is refused: {e}")
        with self.assertRaisesRegex(V.VarsError, "NOT_ASSESSED"):
            V.verify_cycle_witness_replay(big, all_atoms, gate_mode=False)
        # an entry above the ceiling: verify_cycle cannot replay its prefix and refuses it; the gate admits it on
        # structure as NOT_ASSESSED, like any transition beyond the ceiling (§5; Cycle.lean gateCycle)
        with self.assertRaisesRegex(V.VarsError, "PREFIX_MISMATCH"):
            V.verify_cycle_witness_replay(far, all_atoms, gate_mode=True)
        try:
            self.assertEqual(V.gate_cycle_witness(far, all_atoms), "NOT_ASSESSED")
        except V.VarsError as e:
            self.fail(f"the gate refuses a witness only beyond the host ceiling: {e}")
        k_far, w_far = self._cycle_contract(atoms, "core/k.far", comp, V.H_CYCLE_PROVEN, far)
        # the boundary (Codex PR #7 r1): an entry exactly at the ceiling is replayed and proven; one ATP above is not
        from unittest import mock
        for ceiling, want in ((3, "CYCLE_PROVEN"), (2, "NOT_ASSESSED")):  # cw's entry is 3, its period costs 2
            with mock.patch.dict(SR.G.VERIFIER_LIMITS, {"max_atp": ceiling}):
                try:
                    self.assertEqual(V.gate_cycle_witness(cw, all_atoms), want, f"entry 3, ceiling {ceiling}")
                except V.VarsError as e:
                    self.fail(f"entry 3, ceiling {ceiling}: refused ({e})")
        k_ok, w_ok = self._cycle_contract(atoms, "core/k.cycle", comp, V.H_CYCLE_PROVEN, cw)
        k_big, w_big = self._cycle_contract(atoms, "core/k.big", comp, V.H_CYCLE_PROVEN, big)
        k_nf, w_nf = self._cycle_contract(atoms, "core/k.nf", comp, V.H_K, cw)
        # a witness of another computation (same term, Book I profile) does not settle a contract of this one
        h_env = V.sha256(V.atom_environment([V.sha256(SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=SR.M_H,
                                                                  right=SR.M_H))]))
        other_id = self._put_atom(atoms, V.atom_computation_root(V.sha256(SG.ser(
            SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=SR.M_H, right=SR.M_H)), h_env))
        other = V.Cell(h_schema=V.H_SCHEMA["computation"],
                       h_slot_name=self._put_atom(atoms, V.atom_utf8("core/comp.other")), h_payload=other_id)
        k_other, w_other = self._cycle_contract(atoms, "core/k.other", other, V.H_CYCLE_PROVEN, cw)
        # the boundary: without required_comp, a contract expecting H_CYCLE_PROVEN settles on an attestation alone
        k_att = V.Cell(h_schema=V.H_SCHEMA["contract"], h_slot_name=self._put_atom(atoms, V.atom_utf8("core/k.att")),
                       h_payload=self._put_atom(atoms, V.atom_utf8("attested, not replayed")),
                       slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_CYCLE_PROVEN, V.H_EMPTY))
        w_att = V.Cell(h_schema=V.H_SCHEMA["verdict"], h_slot_name=self._put_atom(atoms, V.atom_utf8("core/k.att.verdict")),
                       h_payload=k_att.id, h_attests=self._hv(atoms, [k_att.id]),
                       slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(atoms, V.atom_utf8(SR.VERIFIER_ID))))
        cells = [cw, big, far, k_ok, w_ok, k_big, w_big, k_far, w_far, k_nf, w_nf, other, k_other, w_other, k_att, w_att]
        self._admit(atoms, cells, sign(cells), c1)
        lens = self.repo.lens("core")
        self.assertTrue(lens["settled"][k_ok.id], "a proven cycle witness settles its contract")
        self.assertFalse(lens["settled"][k_big.id], "a NOT_ASSESSED cycle witness is never a witness")
        self.assertFalse(lens["settled"][k_far.id], "nor is one whose entry is beyond the ceiling")
        self.assertFalse(lens["settled"][k_nf.id], "a cycle witness answers only H_CYCLE_PROVEN")
        self.assertFalse(lens["settled"][k_other.id], "a cycle witness answers only for its own computation")
        self.assertTrue(lens["settled"][k_att.id], "without required_comp, Settled is an attestation (ASSURANCE.md)")

    def _commit_files(self, files: dict[str, bytes], msg: str) -> str:
        """Commit `files` on branch main of the scratch repository (beside its refs/vars) and return the commit."""
        g = lambda *a: subprocess.run(["git", "-C", str(self.repo_path), *a], capture_output=True, check=True).stdout
        g("checkout", "-q", "-B", "main")
        for path, raw in files.items():
            (self.repo_path / path).parent.mkdir(parents=True, exist_ok=True)
            (self.repo_path / path).write_bytes(raw)
            g("add", path)
        g("commit", "-q", "--allow-empty", "-m", msg)
        return g("rev-parse", "HEAD").decode().strip()

    def test_76_the_release_profile_names_the_gate_the_rules_hash_does_not(self) -> None:
        """H_LENS_KERNEL names the fold and Passes 1–2, not the host's admission (ASSURANCE.md): two commits whose gate
        differs carry the same rules hash and different release profiles. The profile is read from the commit's
        objects; the offline verifier's rules are read from its own bytes; `verify-release` recomputes the profile a
        release names and records INVALID when the commit's files are not those it names."""
        mc = self._minds_chain()
        wasm = V.KERNEL_ATOM
        verifier = f'H_LENS_KERNEL = bytes.fromhex("{V.H_LENS_KERNEL.hex()}")\n'.encode()
        a = self._commit_files({"vars1.py": b"gate one\n", "verify/minds_verify.py": verifier,
                                "kernel/lens.wasm": wasm}, "one")
        b = self._commit_files({"vars1.py": b"gate two\n"}, "two")
        pa, pb = mc.profile_at(self.repo_path, a), mc.profile_at(self.repo_path, b)
        self.assertEqual(pa["rules_carried"], {"v1": V.H_LENS_KERNEL.hex()})
        self.assertEqual(pa["rules_carried"], pb["rules_carried"], "the rules hash does not see the gate change")
        self.assertNotEqual(pa["id"], pb["id"], "the profile does")
        self.assertNotEqual(pa["files"].get("vars1.py"), pb["files"].get("vars1.py"))
        self.assertNotIn("meter.py", pa["files"], "the profile names the files the commit has")
        self.assertEqual(pa["offline_reads"], {"v1": V.H_LENS_KERNEL.hex()})
        c = self._commit_files({"verify/minds_verify.py": verifier.replace(V.H_LENS_KERNEL.hex().encode(), b"ab" * 32)},
                               "three")
        self.assertEqual(mc.profile_at(self.repo_path, c)["offline_reads"], {"other": "ab" * 32},
                         "a verifier naming rules the commit does not carry reads none of them")
        # since O4c the verifier names its rules in a table: each row is read, and only rows the commit carries count
        rows = f"{V.H_LENS_KERNEL.hex()} v1 H_LENS_KERNEL\n{V.H_LENS_KERNEL_V2.hex()} v2 H_LENS_KERNEL_V2\n"
        t = self._commit_files({"verify/minds_verify.py": f'KNOWN_RULES_TABLE = """\n{rows}"""\n'.encode(),
                                "kernel/lens1b.wasm": V.KERNEL1B_ATOM, "kernel2/lens2.wasm": V.KERNEL2_ATOM}, "four")
        self.assertEqual(mc.profile_at(self.repo_path, t)["offline_reads"],
                         {"v1": V.H_LENS_KERNEL.hex(), "v2": V.H_LENS_KERNEL_V2.hex()}, "v1b carried, not in the table")
        here = (ROOT_DIR / "verify" / "minds_verify.py").read_bytes()
        h = self._commit_files({"verify/minds_verify.py": here}, "five")
        self.assertEqual(mc.profile_at(self.repo_path, h)["offline_reads"],
                         {"v1": V.H_LENS_KERNEL.hex(), "v1b": V.H_LENS_KERNEL_V1B.hex(), "v2": V.H_LENS_KERNEL_V2.hex()},
                         "this verifier reads every module the host carries")
        retired = self._commit_files({"kernel/lens1c.wasm": b"\0asm a retired module\n"}, "six")
        self.assertEqual(mc.profile_at(self.repo_path, retired)["rules_carried"].get("v1c"),
                         V.sha256(b"\0asm a retired module\n").hex(),
                         "a retired module is still profiled: the releases that carried it keep their profiles")
        self.assertEqual(mc.profile_at(self.repo_path, a)["id"], pa["id"], "the profile is a function of the commit")
        with self.assertRaisesRegex(V.VarsError, "not a full commit id"):
            mc.profile_at(self.repo_path, "main")

        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        _, good = mc.release(self.repo_path, sk, b, ["test_vars1 OK"], profile=pb["id"])
        _, wrong = mc.release(self.repo_path, sk, a, ["test_vars1 OK"], profile=pb["id"])  # names b's files
        repo = V.GitVarsRepo(self.repo_path)
        atoms, cells, _ = repo.read_cas_tree(repo.ref_commit("minds"))
        stmt = V.parse_utf8(atoms[cells[good["decision"]].h_payload])
        self.assertEqual(mc.parse_release_profile(stmt)[:3], (b, V.H_LENS_KERNEL, pb["id"]))
        self.assertEqual(mc.parse_release(stmt), (b, V.H_LENS_KERNEL, None), "older readers still parse it")
        fake = lambda repo_dir, sha, rules, **kw: (["test_vars1 OK"], True)
        _, ok, lines = mc.verify_release(self.repo_path, sk2, good["decision"], "second", checks=fake)
        self.assertTrue(ok)
        self.assertIn(f"release profile {pb['id'][:12]} is the commit's OK", lines)
        _, ok, lines = mc.verify_release(self.repo_path, sk2, wrong["decision"], "second", checks=fake)
        self.assertFalse(ok, "every check passed, but the commit's files are not the ones the release names")
        self.assertIn(f"release profile {pb['id'][:12]} is the commit's FAILED", lines)
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][good["decision"]])
        self.assertFalse(lens["settled"][wrong["decision"]])

        # The earlier reader (before profiles, main@21ffb48) matched this prefix only; it still reads a new statement
        old = r"^minds release main@([0-9a-f]{40}) rules@([0-9a-f]{64})(?: sigma-glyph@([0-9a-f]{40}))?(?: primitives@([0-9a-f]{40}))?;"
        self.assertEqual(re.match(old, stmt).groups()[:2], (b, V.H_LENS_KERNEL.hex()))
        self.assertTrue(stmt.endswith(f"; profile@{pb['id']}"))
        fresh = self._commit_files({"fresh": b"f"}, "a commit no release names yet")
        for bad in (["a; b OK"], ["profile@" + "0" * 64]):  # without the guard, these would be recorded
            with self.assertRaisesRegex(V.VarsError, "may not contain"):
                mc.release(self.repo_path, sk, fresh, bad, profile=pb["id"])
        with self.assertRaisesRegex(V.VarsError, "lowercase hex"):  # Codex PR #4 r2 F3
            mc.release(self.repo_path, sk, fresh, ["x OK"], profile="0" * 64 + "; extra")
        with self.assertRaisesRegex(V.VarsError, "malformed profile"):
            mc.parse_release_profile(f"minds release main@{fresh} rules@{V.H_LENS_KERNEL.hex()}; checks: x OK; "
                                     f"profile@{'0' * 64}; extra")
        with self.assertRaisesRegex(V.VarsError, "malformed profile"):  # `$` would admit the newline
            mc.parse_release_profile(f"minds release main@{fresh} rules@{V.H_LENS_KERNEL.hex()}; checks: x OK; "
                                     f"profile@{'0' * 64}\n")

        # A symlink's blob is a name, not the bytes that run (Codex PR #4 r1 F1): a profile path must be a regular file
        (self.repo_path / "kernel" / "body.mjs").write_bytes(b"// runner\n")
        (self.repo_path / "kernel" / "run.mjs").symlink_to("body.mjs")
        g = lambda *x: subprocess.run(["git", "-C", str(self.repo_path), *x], capture_output=True, check=True).stdout
        g("add", "kernel/body.mjs", "kernel/run.mjs")
        g("commit", "-q", "-m", "link")
        link = g("rev-parse", "HEAD").decode().strip()
        with self.assertRaisesRegex(V.VarsError, "kernel/run.mjs .* is not a regular file"):
            mc.profile_at(self.repo_path, link)
        # nor through a directory on the way (Codex PR #4 r2 F1): `kernel -> actual-kernel`
        g("rm", "-q", "-r", "--cached", "kernel")
        (self.repo_path / "kernel").rename(self.repo_path / "actual-kernel")
        (self.repo_path / "actual-kernel" / "run.mjs").unlink()
        (self.repo_path / "actual-kernel" / "run.mjs").write_bytes(b"// runner\n")
        (self.repo_path / "kernel").symlink_to("actual-kernel")
        g("add", "kernel", "actual-kernel")
        g("commit", "-q", "-m", "linked directory")
        with self.assertRaisesRegex(V.VarsError, "kernel at .* is not a regular file"):
            mc.profile_at(self.repo_path, g("rev-parse", "HEAD").decode().strip())

        # Profiled code can load any file of the commit (Codex PR #4 r3–r6: a module shadowing the standard library's,
        # bytecode, a package, a namespace module, a ZIP on its path), so every tracked file is profiled
        g("rm", "-q", "--cached", "kernel")
        (self.repo_path / "kernel").unlink()
        g("commit", "-q", "-m", "no link")
        base = g("rev-parse", "HEAD").decode().strip()
        shadow = self._commit_files({"json.py": b"raise SystemExit\n"}, "a module named like the stdlib's")
        self.assertIn("json.py", mc.profile_at(self.repo_path, shadow)["files"])
        self.assertNotEqual(mc.profile_at(self.repo_path, shadow)["id"], mc.profile_at(self.repo_path, base)["id"])
        g("rm", "-q", "json.py")
        g("commit", "-q", "-m", "no shadow")
        # a symlink anywhere has no profile: its blob names a target, not the bytes that run
        (self.repo_path / "payload").mkdir()
        (self.repo_path / "payload" / "shadow.txt").write_bytes(b"raise SystemExit\n")
        (self.repo_path / "json.py").symlink_to("payload/shadow.txt")
        g("add", "-A")
        g("commit", "-q", "-m", "a linked module")
        with self.assertRaisesRegex(V.VarsError, "json.py at .* is not a regular file"):
            mc.profile_at(self.repo_path, g("rev-parse", "HEAD").decode().strip())
        g("rm", "-q", "json.py")
        g("rm", "-q", "-r", "payload")
        g("commit", "-q", "-m", "no link")
        bare = mc.profile_at(self.repo_path, g("rev-parse", "HEAD").decode().strip())
        for files in ({"tools/json/__init__.py": b"x = 1\n"}, {"payload/hook.py": b"x = 1\n"},
                      {"verify/__pycache__/minds_verify.cpython-315.pyc": b"x = 1\n"}, {"verify/_fast.so": b"x = 1\n"},
                      {"payload/hooks.zip": b"x = 1\n"}, {"notes/data.txt": b"x = 1\n"}):
            one = self._commit_files(files, "a package or a namespace module")
            p1 = mc.profile_at(self.repo_path, one)
            self.assertIn(next(iter(files)), p1["files"])
            two = self._commit_files({k: b"x = 2\n" for k in files}, "changed")
            self.assertNotEqual(mc.profile_at(self.repo_path, two)["id"], p1["id"], next(iter(files)))
            self.assertNotEqual(p1["id"], bare["id"])
            g("rm", "-q", "-r", str(Path(next(iter(files))).parent))
            g("commit", "-q", "-m", "removed")
        _, linked = mc.release(self.repo_path, sk, link, ["test_vars1 OK"], profile=pb["id"])
        _, ok, lines = mc.verify_release(self.repo_path, sk2, linked["decision"], "second", checks=fake)
        self.assertFalse(ok)
        self.assertIn(f"release profile {pb['id'][:12]} is the commit's FAILED", lines)

    def test_80_the_profile_closes_over_what_the_gate_loads(self) -> None:
        """The profile names every file this commit tracks, by the SHA-256 of the bytes git holds for it: whatever
        the profiled code loads from the repository is among them (the interpreters come from the host,
        ASSURANCE.md)."""
        mc = self._minds_chain()
        git = lambda *a: subprocess.run(["git", "-C", str(ROOT_DIR), *a], capture_output=True, check=True).stdout
        head = git("rev-parse", "HEAD").decode().strip()
        files = mc.profile_at(ROOT_DIR, head)["files"]
        tracked = git("ls-tree", "-r", "-z", "--name-only", "--full-tree", head).decode().split("\0")
        self.assertEqual(sorted(files), sorted(t for t in tracked if t))
        for path in ("vars1.py", "kernel/run.mjs", "kernel/lens.wasm", "VARS-1-SPEC.md"):
            self.assertEqual(files[path], V.sha256(git("cat-file", "blob", f"{head}:{path}")).hex(), path)

    def test_77_status_tells_merged_from_settled(self) -> None:
        """`status` reads the chain and main and writes nothing: whether main is released, how far main is past its
        last release, and for each release who has attested it, contradicted it, or not yet answered — counted
        against the evaluators the release itself names, so a release recorded before a join awaits no one."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        pk, pk2 = V.ed25519_pubkey(sk).hex(), V.ed25519_pubkey(sk2).hex()
        one = self._commit_files({"claims.json": json.dumps({"claims": [{"status": "tested"}, {"status": "assumed"},
                                                                      {"status": "tested"}]}).encode()}, "one")
        mc.init(self.repo_path, sk)
        _, r1 = mc.release(self.repo_path, sk, one, ["test_vars1 OK"])
        mc.join(self.repo_path, sk, bytes.fromhex(pk2), "second")
        two = self._commit_files({"x": b"x"}, "two")
        three = self._commit_files({"y": b"y"}, "three")
        _, r2 = mc.release(self.repo_path, sk, two, ["test_vars1 OK"])
        _, r3 = mc.release(self.repo_path, sk, three, ["test_vars1 OK"])
        waiting = mc.status(self.repo_path)["unwitnessed_projections"]
        self.assertEqual({w["id"] for w in waiting}, {r2["projection"].hex(), r3["projection"].hex()})
        self.assertTrue(all(w["unwitnessed_by"] == [pk2] for w in waiting))
        mc.verify_release(self.repo_path, sk2, r3["decision"], "second", checks=lambda *a, **kw: (["test_vars1 FAILED"], False))
        before = subprocess.run(["git", "-C", str(self.repo_path), "for-each-ref"], capture_output=True).stdout
        st = mc.status(self.repo_path)
        self.assertEqual(subprocess.run(["git", "-C", str(self.repo_path), "for-each-ref"],
                                        capture_output=True).stdout, before, "status writes nothing")
        rows = {r["commit"]: r for r in st["releases"]}
        self.assertEqual((rows[one]["settled"], rows[one]["attested_by"], rows[one]["awaiting"]), (True, [pk], []),
                         "a release before the join awaits no one")
        self.assertEqual((rows[two]["settled"], rows[two]["attested_by"], rows[two]["awaiting"]), (False, [pk], [pk2]))
        self.assertEqual((rows[three]["settled"], rows[three]["invalid_by"], rows[three]["awaiting"]),
                         (False, [pk2], []), "an INVALID is an answer, and not a settlement")
        self.assertEqual((st["main"], st["main_released"], st["last_released"], st["commits_since_release"]),
                         (three, True, three, 0))
        self.assertEqual(st["unsettled"], sorted([f"minds/release/{two[:12]}", f"minds/release/{three[:12]}"]))
        self.assertEqual(st["claims_at_main"], {"assumed": 1, "tested": 2})
        self.assertEqual(st["rules"], {"id": V.H_LENS_KERNEL.hex(), "name": "v1"})
        self.assertEqual(st["unwitnessed_projections"], [], "a member's verdict also witnesses the chain")
        self._commit_files({"z": b"z"}, "four")
        self._commit_files({"w": b"w"}, "five")
        st = mc.status(self.repo_path)
        self.assertEqual((st["main_released"], st["last_released"], st["commits_since_release"]), (False, three, 2))

    def test_79_status_reads_pass_3(self) -> None:
        """`status` counts what Pass 3 counts, not every stored verdict (Codex PR #4 r1 F3, F4): a verdict that
        attests nothing, an answer superseded by NOT_ASSESSED, and a superseded INVALID leave the member awaited;
        an early release naming no evaluators is read under the scope's current admission policy, so after a
        rotation that replaces the key that attested it, the new key is awaited."""
        import dataclasses
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        pk2 = V.ed25519_pubkey(sk2).hex()
        repo = V.GitVarsRepo(self.repo_path)

        def add(atoms: dict, cells: list, signer: bytes) -> None:
            s = mc.governing_scope(repo)
            tip = repo.ref_commit("minds")
            c = repo.build_candidate_commit("minds", atoms, cells, [V.Seal.sign(signer, x.id, s) for x in cells],
                                            parent_commit=tip)
            repo.admit_and_advance("minds", c, expected_old=tip)

        def row(did: bytes) -> dict:
            return next(r for r in mc.status(self.repo_path)["releases"] if r["id"] == did.hex())

        def answer(did: bytes, ok: bool) -> V.Cell:
            mc.verify_release(self.repo_path, sk2, did, "second", checks=lambda *a, **kw: (["x OK" if ok else "x FAILED"], ok))
            atoms, cells, _ = repo.read_cas_tree(repo.ref_commit("minds"))
            return next(c for c in cells.values() if c.h_schema == V.H_SCHEMA["verdict"] and c.h_payload == did
                        and V.parse_utf8(atoms[c.slots[2]]) == "second")

        def withdraw(w: V.Cell) -> None:
            a: dict[bytes, bytes] = {}
            add(a, [dataclasses.replace(w, h_supersedes=mc._put(a, V.atom_hvec([w.id])),
                                        h_loss=mc._put(a, V.atom_utf8("withdrawn")),
                                        slots=(V.H_EMPTY, V.H_NOT_ASSESSED, w.slots[2]))], sk2)

        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, bytes.fromhex(pk2), "second")
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        a: dict[bytes, bytes] = {}
        add(a, [V.Cell(V.H_SCHEMA["verdict"], mc._put(a, V.atom_utf8("minds/no-attests")), r1["decision"],
                       slots=(V.H_EMPTY, V.H_ATTESTED, mc._put(a, V.atom_utf8("second"))))], sk2)
        r = row(r1["decision"])
        self.assertEqual((r["settled"], r["awaiting"]), (False, [pk2]), "a verdict attesting nothing is no answer")

        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        withdraw(answer(r2["decision"], True))
        r = row(r2["decision"])
        self.assertEqual((r["settled"], r["awaiting"], pk2 in r["attested_by"]), (False, [pk2], False),
                         "a superseded ATTESTED is no answer")

        _, r3 = mc.release(self.repo_path, sk, "d" * 40, ["x OK"])
        w = answer(r3["decision"], False)
        self.assertEqual((row(r3["decision"])["invalid_by"], row(r3["decision"])["awaiting"]), ([pk2], []))
        withdraw(w)
        r = row(r3["decision"])
        self.assertEqual((r["invalid_by"], r["awaiting"]), ([], [pk2]), "a superseded INVALID is no answer")

        # a foreign INVALID, cross-sealed by an evaluator: the cross-seal is edge authority, not Pass 3's endorsement
        # (Codex PR #4 r2 F2); the evaluator is still awaited, and its own attestation settles the release
        _, r4 = mc.release(self.repo_path, sk, "e" * 40, ["x OK"])
        key = b"\x09" * 32
        a = {}
        pol = mc._policy(a, 1, [V.ed25519_pubkey(key)])
        peer = V.Cell(V.H_SCHEMA["scope"], mc._put(a, V.atom_utf8("peer/SCOPE")), mc._put(a, V.atom_utf8("peer")),
                      slots=(pol, pol, V.H_LENS_KERNEL))
        bad = V.Cell(V.H_SCHEMA["verdict"], mc._put(a, V.atom_utf8("peer/invalid")), r4["decision"],
                     slots=(V.H_EMPTY, V.H_VERDICT_INVALID, mc._put(a, V.atom_utf8("second"))))
        acc = V.Cell(V.H_SCHEMA["acceptance"], mc._put(a, V.atom_utf8("minds/import-invalid")), bad.id,
                     slots=(mc._put(a, V.atom_utf8("peer")), peer.id))
        s = mc.governing_scope(repo)
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", a, [peer, bad, acc],
                                        [V.Seal.sign(key, peer.id, peer.id), V.Seal.sign(key, bad.id, peer.id),
                                         V.Seal.sign(sk2, bad.id, s), V.Seal.sign(sk, acc.id, s)], parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)
        lens = repo.lens("minds")
        self.assertTrue(lens["active"][bad.id] and not lens["stale"][bad.id])
        r = row(r4["decision"])
        self.assertEqual((r["settled"], r["invalid_by"], r["awaiting"]), (False, [], [pk2]))
        answer(r4["decision"], True)
        r = row(r4["decision"])
        self.assertEqual((r["settled"], r["invalid_by"], pk2 in r["attested_by"]), (True, [], True))

        # an early release, naming no evaluators: the scope's admission policy, current at the tip
        a = {}
        d = V.Cell(V.H_SCHEMA["decision"], mc._put(a, V.atom_utf8("minds/release/cccccccccccc")),
                   mc._put(a, V.atom_utf8(f"minds release main@{'c' * 40} rules@{V.H_LENS_KERNEL.hex()}; checks: x OK")),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
        v = V.Cell(V.H_SCHEMA["verdict"], mc._put(a, V.atom_utf8("minds/legacy")), d.id,
                   h_attests=mc._put(a, V.atom_hvec([d.id])),
                   slots=(V.H_EMPTY, V.H_ATTESTED, mc._put(a, V.atom_utf8("minds-maintainer"))))
        add(a, [d, v], sk)
        r = row(d.id)
        self.assertEqual((r["settled"], r["threshold"], r["awaiting"]), (True, 1, []),
                         "1-of-2 admission: the maintainer alone settles it, and a Settled release awaits no one")
        a = {}
        pol = mc._policy(a, 1, [bytes.fromhex(pk2)])
        add(a, [V.Cell(V.H_SCHEMA["scope"], mc._put(a, V.atom_utf8("minds/SCOPE")), mc._put(a, V.atom_utf8("new roster")),
                       h_supersedes=mc._put(a, V.atom_hvec([mc.governing_scope(repo)])),
                       h_loss=mc._put(a, V.atom_utf8("replace the maintainer")), slots=(pol, pol, V.H_LENS_KERNEL))], sk)
        r = row(d.id)
        self.assertEqual((r["settled"], r["evaluators"], r["attested_by"], r["awaiting"]), (False, [pk2], [], [pk2]))

    def test_78_each_structural_refusal_has_its_own_input(self) -> None:
        """Each refusal below is reached by its own input (the claims' earlier witnesses never reached them, so a
        mutant removing one survived): raw cell and seal bytes written to the CAS as a writer could, a seal on a cell
        the commit lacks, a foreign cell without its scope, a schema cell with a payload. Without its check, the loss,
        magic and schema inputs are admitted; the foreign cell is still refused by the kernel (twin divergence) and
        the stray seal by the generic malformed-commit refusal, so only the reason changes there. A canonical
        neighbour of each is admitted."""
        c0, s0, _ = self._bootstrap_genesis("core")

        def raw_cell(path_raw: bytes, atoms: dict, seals: list, cells: tuple = ()) -> str:
            h = V.sha256(path_raw).hex()
            return self.repo.build_candidate_commit("core", atoms, list(cells), seals, parent_commit=c0,
                                                    extra_tree_entries=[("100644", "blob", f"cas/cells/{h[:2]}/{h[2:]}",
                                                                         path_raw)])

        def refused(regex: str, cand: str) -> None:
            self._gate_refuses(regex, "core", cand, c0)  # by its named check, not by the net for crashes

        # §1.2 rule 1: an eviction without loss, as bytes (the encoder refuses to make it)
        a: dict[bytes, bytes] = {}
        old = self._axiom(a, "core/old", "old")
        new = self._axiom(a, "core/old", "new", supersedes=[old.id])
        raw = bytearray(new.encode())
        raw[8 + 32 * 8: 8 + 32 * 9] = V.H_EMPTY
        refused("eviction cell missing H_loss",
                raw_cell(bytes(raw), a, [V.Seal.sign(self.sk1, V.sha256(bytes(raw)), s0.id),
                                         V.Seal.sign(self.sk1, old.id, s0.id)], cells=(old,)))

        # §1.1: the magic is part of the cell; a cell that differs only there is refused
        ax = self._axiom(a, "core/ax", "ax")
        bad = b"VARX" + ax.encode()[4:]
        refused("missing VAR1 magic", raw_cell(bad, a, [V.Seal.sign(self.sk1, V.sha256(bad), s0.id)]))

        # §1.3: a seal is "SEAL" ‖ …; one whose signature covers another magic is refused for the magic
        pk = V.ed25519_pubkey(self.sk1)
        body = b"SEAX" + ax.id + s0.id + pk
        sx = body + V.ed25519_sign(self.sk1, body)
        hx = V.sha256(sx).hex()
        cand = self.repo.build_candidate_commit("core", a, [ax], [], parent_commit=c0,
                                                extra_tree_entries=[("100644", "blob", f"cas/seals/{hx[:2]}/{hx[2:]}", sx)])
        refused("invalid SEAL length or magic", cand)

        # §3 check 4: a seal names a cell of the commit
        stray = V.Seal.sign(self.sk1, b"\x42" * 32, s0.id)
        refused("Seal target or scope_ctx missing",
                self.repo.build_candidate_commit("core", a, [ax], [V.Seal.sign(self.sk1, ax.id, s0.id), stray],
                                                 parent_commit=c0))

        # §3 check 5: a foreign cell arrives with a self-sealed scope of its origin
        fa: dict[bytes, bytes] = {}
        fx = self._axiom(fa, "peerB/x", "a peerB fact")
        refused("lacks self-sealed foreign SCOPE",
                self.repo.build_candidate_commit("core", fa, [fx], [V.Seal.sign(self.sk_peer, fx.id, fx.id)],
                                                 parent_commit=c0))

        # §1.2 rule 4: a schema cell has an empty payload and no edges
        sa: dict[bytes, bytes] = {}
        schema = V.Cell(V.H_META_SCHEMA, self._put_atom(sa, V.atom_utf8("core/custom")),
                        self._put_atom(sa, V.atom_utf8("a payload")), slots=(self._put_atom(sa, V.atom_utf8("n:u64")),))
        refused("schema definition cell must have H_EMPTY payload",
                self.repo.build_candidate_commit("core", sa, [schema], [V.Seal.sign(self.sk1, schema.id, s0.id)],
                                                 parent_commit=c0))

        # §1.2 rule 5: a decision requiring a computation relies on that computation's cell
        da: dict[bytes, bytes] = {}
        needy = V.Cell(V.H_SCHEMA["decision"], self._put_atom(da, V.atom_utf8("core/needy")),
                       self._put_atom(da, V.atom_utf8("needs a computation")),
                       slots=(V.H_PROVISIONAL,
                              self._put_atom(da, V.atom_computation_root(
                                  V.sha256(b"term"), self._put_atom(da, V.atom_environment([])))),
                              V.H_K, V.H_EMPTY))
        refused("must rely on a matching computation cell",
                self.repo.build_candidate_commit("core", da, [needy], [V.Seal.sign(self.sk1, needy.id, s0.id)],
                                                 parent_commit=c0))

        # the neighbour: the same cells, canonical, admit
        good = V.Cell(V.H_META_SCHEMA, schema.h_slot_name, V.H_EMPTY, slots=schema.slots)
        self._admit({**a, **sa}, [ax, good], [V.Seal.sign(self.sk1, ax.id, s0.id),
                                               V.Seal.sign(self.sk1, good.id, s0.id)], c0)

    def test_81_what_if_reports_what_a_failed_ground_takes_with_it(self) -> None:
        """`what_if` admits a hypothesis through the gate on a candidate commit, moves no ref, and reports every cell
        of its region: those whose statuses change (lost), with their bits before and after, and those that keep
        them through other grounds (held), each with its path from the hypothesis; equal consequences, equal digest."""
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        A, B = self._axiom(a, "core/a", "ground A"), self._axiom(a, "core/b", "ground B")
        X = self._axiom(a, "core/x", "rests on A", relies=[A.id])
        Y = self._axiom(a, "core/y", "rests on X", relies=[X.id])
        Z = self._axiom(a, "core/z", "rests on B", relies=[B.id])
        pol = self._pol(a, 1, [self.pk1, self.pk2])
        G = V.Cell(V.H_SCHEMA["decision"], self._put_atom(a, V.atom_utf8("core/g")), self._put_atom(a, V.atom_utf8("g")),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, pol))
        verdict = lambda n: V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8(f"core/g.{n}")), G.id,
                                   h_attests=self._hv(a, [G.id]),
                                   slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(a, V.atom_utf8(n))))
        V1, V2 = verdict("v1"), verdict("v2")
        W = self._axiom(a, "core/w", "rests on G", relies=[G.id])
        AT = self._axiom(a, "core/attester", "attests G, relies on nothing", attests=[G.id])
        X1 = self._axiom(a, "core/x1", "rests on A and B", relies=[A.id, B.id])
        X2 = self._axiom(a, "core/x2", "rests on X1", relies=[X1.id])
        X3 = self._axiom(a, "core/x3", "rests on X2", relies=[X2.id])
        Y2 = self._axiom(a, "core/y2", "rests on X3 and B", relies=[X3.id, B.id])
        C = self._axiom(a, "core/c", "ground C")
        A2 = self._axiom(a, "core/a2", "rests on C", relies=[C.id])
        pol2 = self._pol(a, 2, [self.pk1, self.pk2])
        G2 = V.Cell(V.H_SCHEMA["decision"], self._put_atom(a, V.atom_utf8("core/g2")), self._put_atom(a, V.atom_utf8("g2")),
                    h_relies=self._hv(a, [C.id]), slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, pol2))
        U1 = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8("core/g2.u1")), G2.id,
                    h_attests=self._hv(a, [G2.id]), slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(a, V.atom_utf8("u1"))))
        cells = [A, B, X, Y, Z, G, V1, W, AT, X1, X2, X3, Y2, C, A2, G2, U1, V2]
        seals = [V.Seal.sign(self.sk1, c.id, s0.id) for c in cells[:-1]] + [V.Seal.sign(self.sk2, V2.id, s0.id)]
        c1 = self._admit(a, cells, seals, c0)
        self.assertTrue(self.repo.lens("core")["settled"][G.id])

        def hypothesis(name, targets):
            h: dict[bytes, bytes] = {}
            cell = self._axiom(h, name, "suppose it fails", invalidates=targets)
            return h, [cell], [V.Seal.sign(self.sk1, cell.id, s0.id)]

        r = self.repo.what_if("core", *hypothesis("core/suppose.a", [A.id]))
        self.assertEqual(self.repo.ref_commit("core"), c1, "no ref moves")
        lost = {x["name"]: x for x in r["lost"]}
        self.assertEqual(set(lost), {"core/a", "core/x", "core/y", "core/x1", "core/x2", "core/x3", "core/y2"})
        self.assertEqual(lost["core/a"]["after"]["invalidated"], True)
        self.assertEqual((lost["core/y"]["before"]["stale"], lost["core/y"]["after"]["stale"]), (False, True))
        self.assertEqual(lost["core/y"]["path"][1:],
                         [A.id.hex(), X.id.hex(), Y.id.hex()], "the path runs hypothesis, A, X, Y")
        self.assertNotIn("core/z", {x["name"] for x in r["lost"] + r["held"]}, "Z rests on B, outside the region")
        self.assertIn("core/y2", lost)
        self.assertEqual(lost["core/y2"]["path"][1:], [A.id.hex(), X1.id.hex(), X2.id.hex(), X3.id.hex(), Y2.id.hex()],
                         "the route of dependence, not the shorter one back through the shared ground B (Gemini §4.2)")
        again = self.repo.what_if("core", *hypothesis("core/suppose.a", [A.id]))
        self.assertEqual((again["digest"], again["transcript"]), (r["digest"], r["transcript"]))
        tl = self.repo.lens("core")
        relies = lambda cid: (set() if tl["cells"][cid].h_relies == V.H_EMPTY
                              else set(V.parse_hvec(tl["atoms"][tl["cells"][cid].h_relies], require_sorted=True)))
        for x in r["lost"] + r["held"]:  # after the hypothesis's own step, each step is relied on or judged
            p = [bytes.fromhex(c) for c in x["path"]]
            self.assertEqual(p[1], A.id, "the hypothesis names A")
            for u, v in zip(p[1:], p[2:]):
                self.assertTrue(u in relies(v) or tl["cells"][u].h_payload == v, (x["name"], u.hex(), v.hex()))

        one = self.repo.what_if("core", *hypothesis("core/suppose.v1", [V1.id]))
        self.assertEqual({x["name"] for x in one["lost"]}, {"core/g.v1"})
        self.assertEqual({x["name"] for x in one["held"]}, {"core/g", "core/w"},
                         "G stays Settled through V2 and W with it; the attester of G does not rely on it (r1 F1)")
        # a change outside the region still carries the reference path that exists (Codex PR #6 r1 F2)
        h, hc, hs = hypothesis("core/suppose.a2", [A2.id])
        out = self.repo.what_if("core", h, hc, hs + [V.Seal.sign(self.sk2, U1.id, s0.id)])
        g2 = next((x for x in out["lost"] if x["name"] == "core/g2"), None)
        self.assertIsNotNone(g2, "the second seal settles G2")
        self.assertEqual((g2["before"], g2["after"]), ({"settled": False}, {"settled": True}))
        self.assertEqual(g2["path"], [U1.id.hex(), G2.id.hex()],
                         "G2 settles through the new seal on its verdict, not back through the ground C it shares with A2")
        both = self.repo.what_if("core", *hypothesis("core/suppose.both", [V1.id, V2.id]))
        self.assertIn("core/g", {x["name"] for x in both["lost"]}, "neither verdict stands: G loses Settled")
        g = next(x for x in both["lost"] if x["name"] == "core/g")
        self.assertEqual((g["before"], g["after"]), ({"settled": True}, {"settled": False}))
        self.assertNotEqual(both["digest"], one["digest"])
        # equal consequences from a different question share the digest, never the transcript
        self.assertEqual(one["context"]["hypothesis"], one["hypothesis"])
        other = self.repo.what_if("core", h, hc, hs)
        self.assertEqual([x["name"] for x in other["lost"]], [x["name"] for x in out["lost"] if x["name"] != "core/g2"])
        h1, c1_, s1_ = hypothesis("core/suppose.v1", [V1.id])
        by2 = self.repo.what_if("core", h1, c1_, [V.Seal.sign(self.sk2, c1_[0].id, s0.id)])
        self.assertEqual(by2["digest"], one["digest"], "a second signer, the same consequences")
        self.assertNotEqual(by2["transcript"], one["transcript"], "but not the same question: the seal key is bound")
        self.assertEqual(by2["context"]["seals"], [[c1_[0].id.hex(), self.pk2.hex()]])
        # assumed: a reader with no key asks what would follow if pk2 sealed it; same consequences, another question
        zero = lambda cid, pk: V.Seal(h_target=cid, h_scope_ctx=s0.id, actor_pubkey=pk, signature=V.ZERO_SIGNATURE)
        before_checked = set(self.repo._checked)
        try:
            sim = self.repo.what_if("core", h1, c1_, [zero(c1_[0].id, self.pk2)], assume=True)
        except V.VarsError as e:
            self.fail(f"an assumed hypothesis by a policy key was refused: {e}")
        self.assertEqual(sim["context"].get("mode"), "assumed")
        self.assertEqual(one["context"].get("mode"), "sealed")
        self.assertEqual(sim["digest"], by2["digest"])
        self.assertEqual(sim["context"]["seals"], by2["context"]["seals"])
        self.assertNotEqual(sim["transcript"], by2["transcript"], "the mode is bound")
        self.assertEqual(set(self.repo._checked), before_checked, "no assumed seal enters this instance's caches")
        with self.assertRaisesRegex(V.VarsError, "Ed25519"):  # its candidate can never be admitted
            self.repo.admit_and_advance("core", sim["candidate"], expected_old=c1)
        with self.assertRaisesRegex(V.VarsError, "Ed25519"):  # nor read as a sealed hypothesis
            self.repo.what_if("core", h1, c1_, [zero(c1_[0].id, self.pk2)])
        with self.assertRaisesRegex(V.VarsError, "zero signature"):  # a real signature is not assumed
            self.repo.what_if("core", h1, c1_, [V.Seal.sign(self.sk2, c1_[0].id, s0.id)], assume=True)
        with self.assertRaisesRegex(V.VarsError, "not weak"):  # the identity point is no key
            self.repo.what_if("core", h1, c1_, [zero(c1_[0].id, b"\x01" + bytes(31))], assume=True)
        outsider = V.ed25519_pubkey(b"\x09" * 32)
        with self.assertRaises(V.VarsError):  # the gate still checks the key against the policy
            self.repo.what_if("core", h1, c1_, [zero(c1_[0].id, outsider)], assume=True)
        self.assertEqual(self.repo.ref_commit("core"), c1)
        # a quorum kept with a thinner margin: G held, its counted endorsements 2 -> 1
        gh = next(x for x in one["held"] if x["name"] == "core/g")
        self.assertEqual(gh.get("endorsements"), {"threshold": 1, "before": 2, "after": 1})
        self.assertNotIn("endorsements", next(x for x in one["held"] if x["name"] == "core/w"))

        h, cs, _ = hypothesis("core/suppose.unsigned", [A.id])
        with self.assertRaises(V.VarsError):
            self.repo.what_if("core", h, cs, [])
        # a hypothesis only the gate refuses (a name reserved for standard schemas) is refused, not evaluated
        with self.assertRaisesRegex(V.VarsError, "reserved for intrinsic standard schemas"):
            self.repo.what_if("core", *hypothesis("core/schema.suppose", [A.id]))
        self.assertEqual(self.repo.ref_commit("core"), c1)
        # the same question one commit later: the same consequences, another tip, another transcript
        q: dict[bytes, bytes] = {}
        Q = self._axiom(q, "core/q", "an unrelated ground")
        self._admit(q, [Q], [V.Seal.sign(self.sk1, Q.id, s0.id)], c1)
        later = self.repo.what_if("core", *hypothesis("core/suppose.a", [A.id]))
        self.assertEqual(later["digest"], r["digest"])
        self.assertNotEqual(later["context"]["tip"], r["context"]["tip"])
        self.assertNotEqual(later["transcript"], r["transcript"], "the tip is bound")

    def test_82_a_release_rests_on_its_checks(self) -> None:
        """A release decision relies on one cell per check, and a member's verdict on that member's own checks, so
        `what-if` on the chain says what a failed check takes with it: a member's check makes its verdict Stale and
        the release loses Settled; the maintainer's check makes the release itself Stale. No ref moves."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        _, r = mc.release(self.repo_path, sk, "a" * 40, ["lake build OK", "test_vars1 OK"])
        mc.verify_release(self.repo_path, sk2, r["decision"], "second",
                          checks=lambda *a, **kw: (["lake build OK", "test_vars1 OK"], True))
        repo = V.GitVarsRepo(self.repo_path)
        lens = repo.lens("minds")
        atoms, cells = lens["atoms"], lens["cells"]
        named = {V.parse_utf8(atoms[c.h_slot_name]): cid for cid, c in cells.items()}
        tag = "minds/release/" + "a" * 12
        self.assertTrue(lens["settled"][r["decision"]])
        self.assertNotEqual(cells[r["decision"]].h_relies, V.H_EMPTY, "the release relies on its checks")
        grounds = V.parse_hvec(atoms[cells[r["decision"]].h_relies], require_sorted=True)
        self.assertEqual(sorted(grounds), sorted([named[f"{tag}/check/00"], named[f"{tag}/check/01"]]))
        self.assertIn("at main@" + "a" * 40, V.parse_utf8(atoms[cells[grounds[0]].h_payload]))
        mine = named[f"{tag}/second/attested/check/00"]
        verdict = named[f"{tag}/second/attested"]
        self.assertNotEqual(cells[verdict].h_relies, V.H_EMPTY, "the member's verdict relies on its own checks")
        self.assertEqual(V.parse_hvec(atoms[cells[verdict].h_relies], require_sorted=True),
                         sorted([mine, named[f"{tag}/second/attested/check/01"]]))
        tip = repo.ref_commit("minds")

        out = mc.what_if(self.repo_path, sk, [mine])  # the maintainer supposes the member's lake build was wrong
        lost = {x["name"]: x for x in out["lost"]}
        self.assertEqual(lost[f"{tag}/second/attested"]["after"].get("stale"), True)
        self.assertEqual((lost[tag]["before"], lost[tag]["after"]), ({"settled": True}, {"settled": False}),
                         "n-of-n: without the member's standing verdict the release is not Settled")
        self.assertEqual(lost[tag]["path"][1:], [mine.hex(), verdict.hex(), r["decision"].hex()])
        # what each would need: the member's verdict a replacement for its fallen check, the release a standing
        # endorsement from that member (its threshold is both keys)
        self.assertEqual(lost[f"{tag}/second/attested"]["needs"].get("grounds"), [mine.hex()])
        pk, pk2 = V.ed25519_pubkey(sk).hex(), V.ed25519_pubkey(sk2).hex()
        self.assertEqual(lost[tag]["needs"].get("endorsements"), {"threshold": 2, "standing": [pk], "fell_away": [pk2]})
        # restored: the member supposes it ran the check again; its replacement verdict stands and the release keeps
        # Settled. The maintainer cannot restore another member's standing with its own key.
        back = mc.what_if(self.repo_path, sk2, [mine], restore=True)
        self.assertIn(tag, {x["name"] for x in back["held"]}, "the release holds through the replacement")
        self.assertIn(f"{tag}/second/attested", {x["name"] for x in back["lost"]}, "the old verdict is still Stale")
        not_mine = mc.what_if(self.repo_path, sk, [mine], restore=True)
        self.assertIn(tag, {x["name"] for x in not_mine["lost"]}, "no replacement is made with another's key")
        self.assertEqual(not_mine["digest"], out["digest"], "restore adds nothing the signer cannot seal")

        out = mc.what_if(self.repo_path, sk, [named[f"{tag}/check/01"]])
        rel = next(x for x in out["lost"] if x["name"] == tag)
        self.assertEqual(rel["after"].get("stale"), True, "the maintainer's own check failing makes the release Stale")
        self.assertEqual(rel["needs"].get("grounds"), [named[f"{tag}/check/01"].hex()])
        self.assertEqual(rel["needs"].get("endorsements"), {"threshold": 2, "standing": sorted([pk, pk2]), "fell_away": []},
                         "a Stale release still says its endorsements stand (Codex PR #9 r1)")
        both = mc.what_if(self.repo_path, sk, [named[f"{tag}/check/01"], mine])
        rel = next(x for x in both["lost"] if x["name"] == tag)
        self.assertEqual(rel["needs"].get("endorsements"), {"threshold": 2, "standing": [pk], "fell_away": [pk2]})
        self.assertEqual(repo.ref_commit("minds"), tip, "no ref moves")

        # the command line: a member's own key, never a maintainer key created on the way (Codex PR #8 r1)
        k2 = Path(self.tmp.name) / "second.key"
        k2.write_text(sk2.hex())
        absent = mc.key_path(self.repo_path)
        self.assertFalse(absent.exists())
        cells_, seed, none = mc.what_if_args(self.repo_path, [mine.hex(), "--key", str(k2)])
        self.assertEqual((cells_, seed, none), ([mine], sk2, None))
        self.assertEqual(next(x for x in mc.what_if(self.repo_path, seed, cells_)["lost"] if x["name"] == tag)["after"],
                         {"settled": False}, "the member's own key seals the hypothesis")
        for args, why in (([mine.hex()], "no key at"), ([mine.hex(), "--key"], "needs a file"),
                          (["--key", str(k2)], "at least one cell"), (["zz", "--key", str(k2)], "not a cell id"),
                          ([mine.hex(), "--assume"], "needs a public key"),
                          ([mine.hex(), "--assume", V.ed25519_pubkey(sk2).hex() + "\n"], "needs a public key"),
                          ([mine.hex() + "\n", "--key", str(k2)], "not a cell id"),
                          ([mine.hex(), "--assume", V.ed25519_pubkey(sk2).hex(), "--key", str(k2)], "exclude")):
            with self.assertRaisesRegex(V.VarsError, why):
                mc.what_if_args(self.repo_path, args)
        self.assertFalse(absent.exists(), "no key was created")
        # no key at all: the member's seals supposed give the member's consequences, under another mode
        cells_, none, pk2 = mc.what_if_args(self.repo_path, [mine.hex(), "--assume", V.ed25519_pubkey(sk2).hex()])
        self.assertEqual((cells_, none, pk2), ([mine], None, [V.ed25519_pubkey(sk2)]))
        real = mc.what_if(self.repo_path, sk2, [mine])
        try:
            sup = mc.what_if(self.repo_path, None, [mine], assume=pk2)
        except V.VarsError as e:
            self.fail(f"the assumed member's hypothesis was refused: {e}")
        self.assertEqual((sup["context"].get("mode"), sup["digest"]), ("assumed", real["digest"]))
        self.assertNotEqual(sup["transcript"], real["transcript"])
        try:
            sup_back = mc.what_if(self.repo_path, None, [mine], restore=True, assume=pk2)
        except V.VarsError as e:
            self.fail(f"the assumed member's restoration was refused: {e}")
        self.assertEqual(sup_back["digest"], mc.what_if(self.repo_path, sk2, [mine], restore=True)["digest"],
                         "restore follows the assumed key")

    def test_84_the_mutant_runner_counts_only_lost_behaviour(self) -> None:
        """tools/run_mutants.py counts a test as a kill only when an assertion fails on what the code does: an
        expected exception not raised, or values that differ. An expected exception raised with another message,
        on one line or several, with a custom `msg` or not, is `wording` (the input is still refused); any other
        error proves nothing. Decided where assertRaises checks, not from the printed text (Codex PR #15 r1)."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("run_mutants", ROOT_DIR / "tools" / "run_mutants.py")
        rm = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(rm)
        fixture = Path(self.tmp.name) / "fixture"
        fixture.mkdir()
        (fixture / "fx.py").write_text(
            "import os\n"
            "import unittest\n"
            "def refuse(msg): raise ValueError(msg)\n"
            "class T(unittest.TestCase):\n"
            "    def test_pass(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected'): refuse('expected')\n"
            "    def test_other_words(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected'): refuse('actual')\n"
            "    def test_other_lines(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected'): refuse('actual\\ncontinued')\n"
            "    def test_other_words_msg(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected', msg='why'): refuse('actual')\n"
            "    def test_callable_form(self):\n"
            "        self.assertRaisesRegex(ValueError, 'expected', refuse, 'actual\\nmore')\n"
            "    def test_not_raised(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected'): pass\n"
            "    def test_not_raised_plain(self):\n"
            "        with self.assertRaises(ValueError): pass\n"
            "    def test_other_exception(self):\n"
            "        with self.assertRaisesRegex(ValueError, 'expected'): raise KeyError('x')\n"
            "    def test_values(self):\n"
            "        self.assertEqual(1, 2)\n"
            "    def test_words_then_values(self):\n"
            "        with self.subTest(1):\n"
            "            with self.assertRaisesRegex(ValueError, 'expected'): refuse('actual')\n"
            "        with self.subTest(2):\n"
            "            self.assertEqual(1, 2)\n"
            "    def test_message_is_a_lookalike(self):\n"
            "        self.fail('\"a\" does not match \"b\"')\n"
            "    def test_named_reason_only(self):\n"  # a `_gate_refuses` whose input the net still refuses
            "        if os.environ.get('MINDS_REFUSAL') != 'semantic': self.fail('refused by the net')\n"
            "    def test_admitted(self):\n"  # a `_gate_refuses` whose input is admitted
            "        self.fail('INVALID INPUT WAS ADMITTED')\n"
            "    def test_semantic_crash(self):\n"  # the run asking only for the refusal crashes
            "        if os.environ.get('MINDS_REFUSAL') == 'semantic': raise KeyError('x')\n"
            "        self.fail('refused by the net')\n")
        env = dict(os.environ)
        got = {t: rm.verdict(f"fx.T.{t}", fixture, env)[0] for t in (
            "test_pass", "test_other_words", "test_other_lines", "test_other_words_msg", "test_callable_form",
            "test_not_raised", "test_not_raised_plain", "test_other_exception", "test_values",
            "test_words_then_values", "test_message_is_a_lookalike")}
        self.assertEqual(got, {
            "test_pass": "none", "test_other_words": "wording", "test_other_lines": "wording",
            "test_other_words_msg": "wording", "test_callable_form": "wording",
            "test_not_raised": "kill", "test_not_raised_plain": "kill", "test_other_exception": "none",
            "test_values": "kill", "test_words_then_values": "kill", "test_message_is_a_lookalike": "kill"})
        # a test that is red without a mutant is named before any mutant runs: it would read as a kill of each
        red = rm.already_red(["fx.T.test_pass", "fx.T.test_values", "fx.T.test_other_exception"], fixture, 2)
        self.assertEqual([x.split(":")[0] for x in red], ["fx.T.test_other_exception", "fx.T.test_values"])
        # a refusal asked for by name: caught with only the refusal asked is `semantic`; caught only by the name is
        # `named`, and only after the run asking only for the refusal passed (a crash there is no ground: P27-F2)
        got = {t: rm.classify(f"fx.T.{t}", fixture, env)[0] for t in
               ("test_named_reason_only", "test_admitted", "test_pass", "test_other_words", "test_semantic_crash")}
        self.assertEqual(got, {"test_named_reason_only": "named", "test_admitted": "semantic", "test_pass": "none",
                               "test_other_words": "wording", "test_semantic_crash": "none"})
        # over all the tests a mutant names, in any order: a declared diagnostic mutant counts only if none catches
        # it semantically (P27-F1), an undeclared one only if one does
        S, N = ("s", "semantic", ""), ("n", "named", "")
        got = {(names, d): rm.decide(rows, d)[0] for names, rows in (("S", [S]), ("N", [N]), ("SN", [S, N]),
                                                                      ("NS", [N, S])) for d in (False, True)}
        self.assertEqual(got, {("S", False): True, ("S", True): False, ("N", False): False, ("N", True): True,
                               ("SN", False): True, ("SN", True): False, ("NS", False): True, ("NS", True): False})
        # Codex's counterexamples on the runner itself (review of f444ba8): a declared diagnostic mutant that one of
        # its tests catches semantically, either order, and one whose semantic run crashes, are not kills
        (fixture / "subject.py").write_text("value = 1\n")
        (fixture / "sx.py").write_text(
            "import os, unittest\nfrom subject import value\nclass T(unittest.TestCase):\n"
            "    def test_semantic(self):\n        self.assertEqual(value, 1)\n"
            "    def test_reason(self):\n"
            "        if os.environ.get('MINDS_REFUSAL') != 'semantic': self.assertEqual(value, 1, 'reason')\n"
            "    def test_crash(self):\n        if value != 1:\n"
            "            if os.environ.get('MINDS_REFUSAL') == 'semantic': raise KeyError('no refusal established')\n"
            "            self.fail('reason')\n")
        root, rm.ROOT = rm.ROOT, fixture
        try:
            m = {"file": "subject.py", "find": "value = 1", "replace": "value = 2", "diagnostic": True}
            got = {k: rm.run(f"m-fx-{k}", dict(m, kills=[f"sx.T.{x}" for x in tests]))[0] for k, tests in (
                ("semantic-first", ["test_semantic", "test_reason"]), ("reason-first", ["test_reason", "test_semantic"]),
                ("reason-only", ["test_reason"]), ("semantic-crash", ["test_crash"]))}
        finally:
            rm.ROOT = root
        self.assertEqual(got, {"semantic-first": False, "reason-first": False, "reason-only": True,
                               "semantic-crash": False})
        self.assertEqual((fixture / "subject.py").read_text(), "value = 1\n", "the runner restores the file")
        # a value held by a check made at import: the mutant counts only if that named check stops the import
        (fixture / "loads.py").write_text("x = 1\n")
        (fixture / "checked.py").write_text("raise RuntimeError('the value is not the one listed')\n")
        (fixture / "other.py").write_text("raise ImportError('no such thing')\n")
        got = {m: rm.import_refuses(m, "the value is not the one listed", fixture, env)[0] for m in ("loads", "checked", "other")}
        self.assertEqual(got, {"loads": False, "checked": True, "other": False})

    def _v2_genesis(self) -> tuple[str, V.Cell, bytes]:
        """A scope under the v2 rules (with the rotation delay of latch 4a) from genesis: roster {pk1, pk2},
        threshold 1."""
        atoms = {**V.STD_SCHEMA_ATOMS, V.H_LENS_KERNEL_V2: V.KERNEL2_ATOM}
        pol = self._pol(atoms, 1, [self.pk1, self.pk2])
        s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(atoms, V.atom_utf8("core/SCOPE")),
                    self._put_atom(atoms, V.atom_utf8("core")), slots=(pol, pol, V.H_LENS_KERNEL_V2))
        c0 = self.repo.build_candidate_commit("core", atoms, [*V.STD_SCHEMAS.values(), s0],
                                              [V.Seal.sign(self.sk1, s0.id, s0.id)], parent_commit=None)
        self.repo.admit_and_advance("core", c0, expected_old=None)
        return c0, s0, pol

    def _governing(self, tip: str) -> bytes:
        return self.repo._evaluate_commit_chain("core", self.repo.commit_chain(tip))["active_scope_id"]

    def _rotation(self, s_base: V.Cell, keys: list[bytes], label: str, rules: bytes = V.H_LENS_KERNEL_V2):
        a: dict[bytes, bytes] = {}
        pol = self._pol(a, 1, keys)
        s = V.Cell(V.H_SCHEMA["scope"], self._put_atom(a, V.atom_utf8("core/SCOPE")),
                   self._put_atom(a, V.atom_utf8(label)), h_supersedes=self._hv(a, [s_base.id]),
                   h_loss=self._put_atom(a, V.atom_utf8(f"loss: {label}")), slots=(pol, pol, rules))
        return a, s

    def _tick(self, tip: str, ctx: V.Cell, n: int, sk: bytes | None = None) -> str:
        """`n` commits of one axiom each, sealed under `ctx` by `sk` (sk1 by default)."""
        for _ in range(n):
            a: dict[bytes, bytes] = {}
            x = self._axiom(a, f"core/tick.{tip[:8]}", "a commit")
            tip = self._admit(a, [x], [V.Seal.sign(sk or self.sk1, x.id, ctx.id)], tip)
        return tip

    def test_85_a_rotation_that_removes_keys_without_consent_waits(self) -> None:
        """Under v2 (§4.1 latch 4a) a rotation that removes a key the removed key has not sealed waits:
        the old scope governs the next 16 commits, the removed key's seals count meanwhile, and a second rotation
        is refused (E-24); the new scope governs from the 17th commit after its admission, or from the commit after
        every removed key has sealed it. A rotation that removes nothing, or whose removed keys sealed it, governs
        the next commit, as under v1."""
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "drop pk2")
        t = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)
        self.assertEqual(self._governing(t), s0.id, "pk2 has not consented: the rotation waits")
        lens = self.repo.lens("core")
        self.assertEqual((lens["active"].get(s0.id), lens["active"].get(s1.id)), (True, False),
                         "while it waits the Active local scope is the governing one (Codex PR #16 r1 P2)")
        t = self._tick(t, s0, 1, self.sk2)  # pk2 still seals under S0
        a2, s2 = self._rotation(s0, [self.pk1], "a second rotation")
        self._refused(-24, a2, [s2], [V.Seal.sign(self.sk1, s2.id, s0.id)], t)
        t = self._tick(t, s0, 14)
        self.assertEqual(self._governing(t), s0.id, "15 commits after admission: still waiting")
        t = self._tick(t, s0, 1)
        self.assertEqual(self._governing(t), s1.id, "the 16th commit after admission ends the wait")
        lens = self.repo.lens("core")
        self.assertEqual((lens["active"].get(s0.id), lens["active"].get(s1.id)), (False, True))
        a3: dict[bytes, bytes] = {}
        x = self._axiom(a3, "core/late", "pk2 after its removal")
        self._refused(-13, a3, [x], [V.Seal.sign(self.sk2, x.id, s1.id)], t)

        # consent at admission: the removed key sealed the new scope too
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "pk2 agrees")
        t = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id), V.Seal.sign(self.sk2, s1.id, s0.id)], c0)
        self.assertEqual(self._governing(t), s1.id)

        # late consent: the removed key seals the waiting scope three commits later
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "pk2 agrees later")
        t = self._tick(self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0), s0, 2)
        self.assertEqual(self._governing(t), s0.id)
        t = self._admit({}, [], [V.Seal.sign(self.sk2, s1.id, s0.id)], t)
        self.assertEqual(self._governing(t), s1.id, "every removed key has sealed it")
        lens = self.repo.lens("core")
        self.assertEqual((lens["active"].get(s0.id), lens["active"].get(s1.id)), (False, True))

        # a rotation that removes no key governs the next commit
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1, self.pk2], "same roster")
        t = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)
        self.assertEqual(self._governing(t), s1.id)


        # under v1 nothing waits: a removal that also names other rules passes the fold (the gate then asks for
        # its rules-change decision, a separate step)
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._bootstrap_genesis("core")
        a, s1 = self._rotation(s0, [self.pk1], "drop pk2 under v1, other rules", rules=V.H_LENS_KERNEL_V1B)
        a[V.H_LENS_KERNEL_V1B] = V.KERNEL1B_ATOM
        cand = self.repo.build_candidate_commit("core", a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], parent_commit=c0)
        try:
            self.repo._fold_twin("core", self.repo.chain_deltas(self.repo.commit_chain(cand)))
        except V.VarsError as e:
            self.fail(f"the fold refuses a v1 rotation for a rule only v2 has: {e}")

    def test_86_a_v2_build_answers_what_the_v2_rules_answer_on_rotations(self) -> None:
        """A build of the v2 rules (`kernel2/`: the pinned one, or, with MINDS_KERNEL2_WASM, a mutant built by
        tools/run_mutants.py) gives the pinned v2 kernel's output, byte for byte, on chains that wait, end their wait,
        consent at once or late, remove nothing, a removal that also names other rules (a rules change, which waits
        its full delay), and a second rotation while one waits, which v2 refuses: the same code. On a v1 chain whose rotation removed a key it gives v1's
        own output: in a v1 epoch a rotation takes effect at once, so a v1 history is read as v1 read it (the
        reproduce evidence of a v1 -> v2 change). It refuses more commits than input bytes (E-7), as v1b does."""
        module = os.environ.get("MINDS_KERNEL2_WASM")
        built = V.KernelRunner(V.H_LENS_KERNEL_V2, Path(module) if module else None)
        real = V.KernelRunner(V.H_LENS_KERNEL_V2)
        self.addCleanup(built.close)
        self.addCleanup(real.close)
        inputs: list[bytes] = []
        at = lambda tip: inputs.append(self.repo.lens("core", at=tip)["kernel_input"])  # noqa: E731

        def candidate(a, cells, seals, parent):
            c = self.repo.build_candidate_commit("core", a, cells, seals, parent_commit=parent)
            inputs.append(V.kernel_facts("core", self.repo.chain_deltas(self.repo.commit_chain(c)))[0])

        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "drop pk2")
        t = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)
        at(t)
        a2, s2 = self._rotation(s0, [self.pk1], "a second rotation")
        candidate(a2, [s2], [V.Seal.sign(self.sk1, s2.id, s0.id)], t)
        t = self._tick(t, s0, 15)
        at(t)
        t = self._tick(t, s0, 1)
        at(t)
        t = self._tick(t, s1, 1)
        at(t)
        for keys, sks, label in (([self.pk1], [self.sk1, self.sk2], "pk2 agrees"),
                                 ([self.pk1, self.pk2], [self.sk1], "same roster")):
            self.tmp.cleanup(); self.setUp()
            c0, s0, _ = self._v2_genesis()
            a, s1 = self._rotation(s0, keys, label)
            t = self._admit(a, [s1], [V.Seal.sign(k, s1.id, s0.id) for k in sks], c0)
            at(self._tick(t, s1, 1))
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "pk2 agrees later")
        t = self._tick(self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0), s0, 2)
        at(t)
        t = self._tick(self._admit({}, [], [V.Seal.sign(self.sk2, s1.id, s0.id)], t), s1, 1)
        at(t)
        a, s2 = self._rotation(s1, [self.pk1], "drop pk2 again")  # pk2 is already gone: nothing removed
        at(self._admit(a, [s2], [V.Seal.sign(self.sk1, s2.id, s1.id)], t))
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._v2_genesis()
        a, s1 = self._rotation(s0, [self.pk1], "drop pk2, other rules", rules=V.H_LENS_KERNEL_V1B)
        a[V.H_LENS_KERNEL_V1B] = V.KERNEL1B_ATOM
        candidate(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)

        # under v1 the same removal takes effect at once, and v2 reads a v1 epoch as v1 does: on the v2 encoding of
        # that v1 chain it gives v1's output on its v1 encoding, byte for byte
        self.tmp.cleanup(); self.setUp()
        c0, s0, _ = self._bootstrap_genesis("core")
        a, s1 = self._rotation(s0, [self.pk1], "drop pk2 under v1", rules=V.H_LENS_KERNEL)
        t = self._admit(a, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c0)
        for tip in (t, self._tick(t, s1, 1)):
            deltas = self.repo.chain_deltas(self.repo.commit_chain(tip))
            v2_input = V.kernel_facts("core", deltas, V.H_LENS_KERNEL_V2)[0]
            inputs.append(v2_input)
            try:
                as_v2 = built.run(v2_input)
            except V.KernelRefusal as e:
                self.fail(f"the build refuses a v1 history: {e}")
            self.assertEqual(as_v2, V.kernel_runner(V.H_LENS_KERNEL).run(V.kernel_facts("core", deltas)[0]),
                             "a v1 history read by v2 is read as v1 read it, removal included")
        # the commit bound: an input claiming more commits than it has bytes
        bounded = bytearray(inputs[0])
        bounded[4:8] = (len(bounded) + 1).to_bytes(4, "little")
        inputs.append(bytes(bounded))

        def outcome(runner, ki):
            try:
                return runner.run(ki).hex()
            except V.KernelRefusal as e:
                return f"E{e.code}"
        got = [(outcome(real, ki), outcome(built, ki)) for ki in inputs]
        self.assertEqual([b for _, b in got], [r for r, _ in got])
        self.assertEqual([r for r, _ in got if r.startswith("E")], ["E-24", "E-7"],
                         "a second rotation while one waits is refused, and the claim of too many commits")

    def _layers(self, scope: str, cand: str, runner: "V.KernelRunner") -> tuple:
        """Each layer of the fold on its own, on a candidate commit: the twin's refusal (or None) and the rules
        kernel's refusal code (or None), the kernel being `runner` (a build under test)."""
        deltas = self.repo.chain_deltas(self.repo.commit_chain(cand))
        try:
            self.repo._fold_twin(scope, deltas)
            twin = None
        except V.VarsError as e:
            twin = str(e)
        try:
            runner.run(V.kernel_facts(scope, deltas)[0])
            code = None
        except V.KernelRefusal as e:
            code = e.code
        return twin, code

    def test_87_each_layer_of_a_layered_refusal_refuses_on_its_own(self) -> None:
        """A refusal two layers hold is burned layer by layer (G3): each layer is asked alone, on an input that
        breaks only the rule under test, so a mutant of either layer is seen by that layer's own assertion. The
        kernel is the pinned one, or, with MINDS_KERNEL_WASM, a build of a mutant (tools/run_mutants.py)."""
        module = os.environ.get("MINDS_KERNEL_WASM")
        built = V.KernelRunner(V.H_LENS_KERNEL, Path(module) if module else None)
        self.addCleanup(built.close)

        # §3 step 3, gate.seals: a seal by a key outside the admission policy, beside a member's (so the cell is
        # sealed, and "unsealed" cannot be what refuses it)
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}
        x = self._axiom(a, "core/x", "sealed by a member and an outsider")
        cand = self.repo.build_candidate_commit("core", a, [x], [V.Seal.sign(self.sk1, x.id, s0.id),
                                                                 V.Seal.sign(b"\x09" * 32, x.id, s0.id)], parent_commit=c0)
        twin, code = self._layers("core", cand, built)
        self.assertEqual(twin, "Local seal signer not in active SCOPE policy", "the twin refuses the outsider's seal")
        self.assertEqual(code, -13, "the kernel refuses it, alone, with its own code")

        # §3 step 3, gate.scope-rules: the host's check alone (the fold cannot look other rules up, so it has no
        # refusal of its own here)
        other = V.Cell(V.H_SCHEMA["scope"], s0.h_slot_name, s0.h_payload, slots=(s0.slots[0], s0.slots[1], bytes(32)))
        with self.assertRaises(V.VarsError):
            V.check_scope_rules(other)
        for rules in V.RULES:
            V.check_scope_rules(V.Cell(V.H_SCHEMA["scope"], s0.h_slot_name, s0.h_payload,
                                       slots=(s0.slots[0], s0.slots[1], rules)))

        # §1 store.paths: every entry a regular file (`100644`) whose bytes hash to its path. The reader refuses an
        # added entry of another mode whose bytes do hash to its path; the object check refuses bytes that do not,
        # whatever reads them
        raw = V.atom_utf8("an executable atom")
        h = V.sha256(raw).hex()
        exe = self.repo.build_candidate_commit("core", {}, [], [], parent_commit=c0,
                                               extra_tree_entries=[("100755", "blob", f"cas/atoms/{h[:2]}/{h[2:]}", raw)])
        with self.assertRaises(V.VarsError):
            self.repo.chain_deltas(self.repo.commit_chain(exe))
        self.assertEqual(self.repo._checked_object("atoms", bytes.fromhex(h), raw, "p"), raw)
        with self.assertRaises(V.VarsError):
            self.repo._checked_object("atoms", bytes.fromhex(h), raw + b"!", "p")

        # §3 step 2, gate.append-only: the delta reader's own refusal of a change that is not an addition. The
        # entry keeps its mode and is rewritten, and the object check is told the new bytes are what the path
        # names, so only the reader's status check is left to refuse it
        orphan: dict[bytes, bytes] = {}
        h_orphan = self._put_atom(orphan, V.atom_utf8("an atom nothing names"))
        c_orphan = self.repo.build_candidate_commit("core", orphan, [], [], parent_commit=c0)
        self.repo.admit_and_advance("core", c_orphan, expected_old=c0)
        path = f"cas/atoms/{h_orphan.hex()[:2]}/{h_orphan.hex()[2:]}"
        rewritten = self.repo.build_candidate_commit("core", {}, [], [], parent_commit=c_orphan,
                                                     extra_tree_entries=[("100644", "blob", path, V.atom_utf8("other"))])
        checked = V.GitVarsRepo._checked_object
        self.repo = V.GitVarsRepo(self.repo_path)  # no cache from the admissions above
        with unittest.mock.patch.object(V.GitVarsRepo, "_checked_object",
                                        lambda repo, kind, h, raw, p: checked(repo, kind, V.sha256(raw), raw, p)):
            with self.assertRaises(V.VarsError):
                self.repo.chain_deltas(self.repo.commit_chain(rewritten))
        c0 = c_orphan

        # §4.3 rules.change.counterexample-admitted: the counterexample chain passes every check of this gate. Its
        # tip adds a cell whose name only the gate refuses (the rules read no names), so the evidence replays and
        # nothing but the gate's own check of the counterexample stands between it and the rotation
        cx, c1, s_core = self._rules_change_fixture_on("rc")
        cx_lens = self.repo.lens("cx", at=cx[0])
        cx_scope = next(cid for cid, c in cx_lens["cells"].items() if c.h_schema == V.H_SCHEMA["scope"])
        n: dict[bytes, bytes] = {}
        misnamed = self._axiom(n, "cx/a..b", "a name the gate refuses")
        cx_bad = self.repo.build_candidate_commit("cx", n, [misnamed], [V.Seal.sign(self.sk1, misnamed.id, cx_scope)],
                                                  parent_commit=cx[0])
        self._gate_refuses("forbidden path segment", "rc",
                           self._change_rules("rc", c1, s_core, V.H_LENS_KERNEL_V2, [self.sk1], (cx_bad, cx[1]))[0], c1)

        # §3 gate.no-crash: an exception inside the gate (injected here) leaves it as a refusal, from an admission
        # and from a check of a chain. The net turns KeyError, IndexError, TypeError, ValueError and
        # UnicodeDecodeError into refusals; that is what this holds (any other exception would still escape)
        for exc in (KeyError("injected"), IndexError("injected"), TypeError("injected"), ValueError("injected"),
                    UnicodeDecodeError("utf-8", b"\xff", 0, 1, "injected")):
            with unittest.mock.patch.object(V.GitVarsRepo, "_check_commit", side_effect=exc):
                for call in (lambda: self.repo.admit_and_advance("core", exe, expected_old=c0),
                             lambda: self.repo.check_chain("core", exe)):
                    try:
                        call()
                        self.fail("the injected fault was not seen")
                    except V.VarsError as e:
                        self.assertTrue(str(e).startswith(f"malformed commit refused ({type(exc).__name__}"), str(e))
                    except Exception as e:  # noqa: BLE001 — the point: anything else is a crash
                        self.fail(f"the gate crashed with {e!r} instead of refusing")

        # §2 types.kin1: a kin1 slot holds a KIN1 atom; the type check alone (the replay that reads the input
        # behind it would refuse the wrong bytes for another reason)
        kin = {V.sha256(V.atom_kin1(b"input")): V.atom_kin1(b"input"), V.sha256(V.atom_utf8("input")): V.atom_utf8("input")}
        V.check_slot_type(V.sha256(V.atom_kin1(b"input")), "kin1", kin, {})
        with self.assertRaises(V.VarsError):
            V.check_slot_type(V.sha256(V.atom_utf8("input")), "kin1", kin, {})

        # §2 cycle_witness, payloads.cycle-witness: the gate's own bound, with Book I's verify_cycle (the second
        # layer, not this repository's) made to accept anything
        cw = lambda actions, cost: V.Cell(  # noqa: E731
            V.H_SCHEMA["cycle_witness"], V.sha256(b"name"), V.H_EMPTY,
            slots=(bytes(32), V.sha256(V.atom_u64(0)), V.sha256(V.atom_u64(actions)), V.sha256(V.atom_u64(cost))))
        u64s = {V.sha256(V.atom_u64(n)): V.atom_u64(n) for n in (0, 1, 2, 3)}
        with unittest.mock.patch.object(V, "verify_cycle_witness_replay", return_value="CYCLE_PROVEN"):
            self.assertEqual(V.gate_cycle_witness(cw(2, 3), u64s), "CYCLE_PROVEN")
            for actions, cost in ((0, 3), (3, 2)):
                with self.assertRaises(V.VarsError, msg=f"{actions} actions, cost {cost}"):
                    V.gate_cycle_witness(cw(actions, cost), u64s)

    def _variant(self) -> bytes:
        """Register, for this test only, a second v2-encoded rules module (`kernel2/lens2-test-variant.wasm`, the
        feature `test-variant`; never pinned in RULES): an inactive ground leaves its dependents as they are, and a
        cell relying on three grounds is refused. Returns its id."""
        path = V.KERNEL2_DIR / "lens2-test-variant.wasm"
        raw = path.read_bytes()
        h = V.sha256(raw)
        for table, value in ((V.RULES, V.Rules(path, "v2", frozenset({-7}), rotation_delay=16)), (V.RULES_ATOMS, raw),
                             (V.RULES_MODULES, path)):
            patch = unittest.mock.patch.dict(table, {h: value})
            patch.start()
            self.addCleanup(patch.stop)
        return h

    def _veto(self, s_gov: V.Cell, s_wait: V.Cell, cell: bytes, label: str, sk: bytes | None = None):
        """A veto of the waiting rules change `s_wait` (§4.1 latch 4b): its evidence `cell`, read at the veto's own
        commit, sealed under the governing `s_gov` by `sk` (sk2 by default), with the veto schema it is an instance
        of."""
        sch, a = V.veto_schema("core")
        v = V.Cell(sch.id, self._put_atom(a, V.atom_utf8(f"core/veto.{label}")),
                   self._put_atom(a, V.atom_utf8("this change alters a record the chain had")),
                   slots=(s_wait.id, cell))
        return a, [sch, v], [V.Seal.sign(sk or self.sk2, x.id, s_gov.id) for x in (sch, v)]

    def test_88_a_rules_change_under_v2_waits_and_a_veto_shows_a_difference_on_this_chain(self) -> None:
        """Under v2 (§4.1 latch 4b) a rotation to other rules waits 16 commits whatever its consent, and both rules
        read every commit of its window (a commit the new rules refuse is refused). A veto cancels it for good, and
        is admitted only with evidence on this chain: a commit inside the window and a cell born at or before the
        rotation to which the old and the new rules give different bits there. A veto in the window's last commit
        counts; after it the wait is over (a new rotation is admitted at once), and the same change cannot come back
        as equivalent, the history now showing the difference; a change nobody vetoes governs after 16."""
        VAR = self._variant()
        module = os.environ.get("MINDS_KERNEL2_WASM")
        built = V.KernelRunner(V.H_LENS_KERNEL_V2, Path(module) if module else None)
        self.addCleanup(built.close)
        inputs: list[bytes] = []

        def grounds():
            c0, s0, _ = self._v2_genesis()
            a: dict[bytes, bytes] = {}
            A, X = self._axiom(a, "core/a", "a ground"), None
            X = self._axiom(a, "core/x", "rests on A", relies=[A.id])
            return s0, A, X, self._admit(a, [A, X], [V.Seal.sign(self.sk1, x.id, s0.id) for x in (A, X)], c0)

        def change(parent, base, label):
            cand, s_new, _ = self._change("equivalent", "core", parent, base, VAR, label=label)
            self.repo.admit_and_advance("core", cand, expected_old=parent)
            return cand, s_new

        def invalidate(tip, s_gov, target, label):
            a: dict[bytes, bytes] = {}
            I = self._axiom(a, f"core/not.{label}", "the ground fails", invalidates=[target.id])
            return self._admit(a, [I], [V.Seal.sign(self.sk1, I.id, s_gov.id)], tip), I

        s0, A, X, c1 = grounds()
        t, s1 = change(c1, s0, "variant")
        self.assertEqual((self._governing(t), self.repo.lens("core")["rules"]), (s0.id, V.H_LENS_KERNEL_V2),
                         "a rules change waits")
        # both rules read the window: a cell relying on three grounds is the variant's refusal
        b: dict[bytes, bytes] = {}
        gs = [self._axiom(b, f"core/g{i}", f"ground {i}") for i in range(3)]
        w = self._axiom(b, "core/w", "rests on three grounds", relies=[g.id for g in gs])
        self._gate_refuses("must be read by the new rules too", "core", self.repo.build_candidate_commit(
            "core", b, [*gs, w], [V.Seal.sign(self.sk1, x.id, s0.id) for x in (*gs, w)], parent_commit=t), t)
        y: dict[bytes, bytes] = {}
        Y = self._axiom(y, "core/y", "rests on A, born in the window", relies=[A.id])
        t_y = self._admit(y, [Y], [V.Seal.sign(self.sk1, Y.id, s0.id)], t)
        t_inv, I = invalidate(t_y, s0, A, "a")  # under v2 X and Y go stale; under the variant they do not
        inputs.append(self.repo.lens("core")["kernel_input"])
        bad = (("a record the chain had", Y.id, "young"),
               ("no difference on this chain", A.id, "same"))
        for why, cell, label in bad:
            a, cells, seals = self._veto(s0, s1, cell, label)
            self._gate_refuses(why, "core", self.repo.build_candidate_commit("core", a, cells, seals, parent_commit=t_inv),
                               t_inv)
        n: dict[bytes, bytes] = {}
        note = V.Cell(V.H_META_SCHEMA, self._put_atom(n, V.atom_utf8("core/note/schema")), V.H_EMPTY,
                      slots=(self._put_atom(n, V.atom_utf8("about:cell")),))
        plain = V.Cell(note.id, self._put_atom(n, V.atom_utf8("core/note")), self._put_atom(n, V.atom_utf8("a note")),
                       slots=(s1.id,))  # names the waiting scope, and is no veto
        self._gate_refuses("is a veto, of the veto schema", "core", self.repo.build_candidate_commit(
            "core", n, [note, plain], [V.Seal.sign(self.sk2, x.id, s0.id) for x in (note, plain)], parent_commit=t_inv),
            t_inv)
        a, cells, seals = self._veto(s0, s1, X.id, "x")
        t_veto = self._admit(a, cells, seals, t_inv)
        inputs.append(self.repo.lens("core")["kernel_input"])
        tip = self._tick(t_veto, s0, 16)
        self.assertEqual((self._governing(tip), self.repo.lens("core")["rules"]), (s0.id, V.H_LENS_KERNEL_V2),
                         "a vetoed change never governs")
        self.assertFalse(self.repo.lens("core")["active"].get(s1.id), "nor is it Active")
        tip = self._admit({}, [], [V.Seal.sign(self.sk2, s1.id, s0.id)], tip)  # a later seal on it latches nothing
        self.assertEqual(self._governing(tip), s0.id)
        self.assertFalse(self.repo.lens("core")["active"].get(s1.id))
        inputs.append(self.repo.lens("core")["kernel_input"])
        # the wait is over: a new rotation is admitted at once (no E-24), and the vetoed change cannot come back as
        # equivalent, since the history now shows the difference the veto named
        r: dict[bytes, bytes] = {}
        s3 = self._scope_cell(r, "core", "after the veto", (1, [self.pk1, self.pk2]), h_supersedes=self._hv(r, [s0.id]),
                              h_loss=self._put_atom(r, V.atom_utf8("roster unchanged")))
        s3 = V.Cell(s3.h_schema, s3.h_slot_name, s3.h_payload, h_supersedes=s3.h_supersedes, h_loss=s3.h_loss,
                    slots=(s3.slots[0], s3.slots[1], V.H_LENS_KERNEL_V2))
        tip = self._admit(r, [s3], [V.Seal.sign(self.sk1, s3.id, s0.id)], tip)
        self.assertEqual(self._governing(tip), s3.id)
        cand, _, _ = self._change("equivalent", "core", tip, s3, VAR, label="variant-again")
        self._gate_refuses("the new rules do not give the old rules' output", "core", cand, tip)

        # a change nobody vetoes governs after its 16 commits
        self.tmp.cleanup(); self.setUp()
        VAR = self._variant()
        s0, A, X, c1 = grounds()
        t2, s2 = change(c1, s0, "variant")
        tip = self._tick(t2, s0, 15)
        self.assertEqual(self._governing(tip), s0.id)
        inputs.append(self.repo.lens("core")["kernel_input"])
        tip = self._tick(tip, s0, 1)
        self.assertEqual((self._governing(tip), self.repo.lens("core")["rules"]), (s2.id, V.H_LENS_KERNEL_V2),
                         "the 16th commit of the window ends it; the next commit is under the new rules")
        inputs.append(self.repo.lens("core")["kernel_input"])  # the change governs, still read by the old rules
        self.assertEqual(self.repo.lens("core", at=self._tick(tip, s2, 1))["rules"], VAR)

        # on a fresh chain, a veto in the window's last commit still counts
        self.tmp.cleanup(); self.setUp()
        VAR = self._variant()
        s0, A, X, c1 = grounds()
        t, s1 = change(c1, s0, "variant")
        tip = self._tick(t, s0, 15)  # commits t+1 ... t+15: no difference yet
        a, cells, seals = self._veto(s0, s1, X.id, "last")
        I = self._axiom(a, "core/not.a", "the ground fails", invalidates=[A.id])
        tip = self._admit(a, [*cells, I], [*seals, V.Seal.sign(self.sk1, I.id, s0.id)], tip)  # t+16: the difference
        inputs.append(self.repo.lens("core")["kernel_input"])                                  # and its veto at once
        self.assertEqual(self._governing(self._tick(tip, s0, 1)), s0.id,
                         "a veto in the window's last commit counts, read at its own commit (Codex PR #20 r1)")

        # the new rules read the commit that rotates to them: a rotation carrying a cell they refuse froze the chain
        self.tmp.cleanup(); self.setUp()
        VAR = self._variant()
        s0, A, X, c1 = grounds()
        b: dict[bytes, bytes] = {}
        gs = [self._axiom(b, f"core/g{i}", f"ground {i}") for i in range(3)]
        w = self._axiom(b, "core/w", "rests on three grounds", relies=[g.id for g in gs])
        cand, _, _ = self._change("equivalent", "core", c1, s0, VAR, label="variant", extra=(b, [*gs, w]))
        self._gate_refuses("the new rules must read the commit that rotates to them", "core", cand, c1)

        def outcome(runner, ki):
            try:
                return runner.run(ki).hex()
            except V.KernelRefusal as e:
                return f"E{e.code}"
        self.assertEqual([outcome(built, ki) for ki in inputs],
                         [outcome(V.kernel_runner(V.H_LENS_KERNEL_V2), ki) for ki in inputs],
                         "a v2 build answers what the pinned v2 answers on these chains")
        # the inputs hold a change that governs, read from their bytes: the pinned module's governing scope names
        # other rules than the genesis scope. None did before Codex's challenge a6cb6991 of the G8 closure, and the
        # property suite makes no rotation to other rules, so these inputs are I10's only rules change.
        import test_vars1_props as PROPS

        def other_rules_govern(ki: bytes) -> bool:
            cells = PROPS.read_kernel_input(ki)[2]
            scopes = [c for c in cells if c[1] == V.H_SCHEMA["scope"] and c[3] == 0]
            governing = cells[int.from_bytes(V.kernel_runner(V.H_LENS_KERNEL_V2).run(ki)[:4], "little")]
            return governing[5][2] != min(scopes, key=lambda c: c[4])[5][2]
        self.assertEqual(sorted({other_rules_govern(ki) for ki in inputs}), [False, True],
                         "the inputs hold a rules change that governs, and ones that wait or are vetoed")
        # I10 and I9 on these chains: the model's v2 fold (proofs/Vars1/Fold2.lean, compiled as vars1fold) gives the
        # pinned module's scope and latches through a rules change that waits, is vetoed, or governs after 16
        if not (PROPS.FOLD_BIN.exists() and PROPS.EXEC_BIN.exists()):
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("vars1fold and vars1exec are not built, and MINDS_REQUIRE_LEAN=1 requires them")
            return
        self.assertEqual([PROPS.lean_checks(ki, V.kernel_runner(V.H_LENS_KERNEL_V2).run(ki)) for ki in inputs],
                         [[] for _ in inputs])

    def test_89_the_host_reads_typed_references_as_the_f42_oracle_does(self) -> None:
        """F42 (RULES-V2.md §8): v2's typed references, descriptor -> mask -> reference positions, as the host reads
        them (`schema_cell_mask`, `cell_refs`), equal the answers of an oracle that does not call the host's parser:
        `proofs/Vars1/Mask.lean`, whose answers are `proofs/vectors/f42.json` (CI regenerates them with the oracle). The
        standard verdict and acceptance schemas name the descriptors the vectors give them."""
        doc = json.loads((ROOT_DIR / "proofs" / "vectors" / "f42.json").read_text())
        self.assertEqual(doc["format"], "minds.f42-vectors@1")
        std = {k: V.STD_SCHEMAS[k] for k in ("verdict", "acceptance")}
        for case in doc["refs"]:
            if case["schema"] != "custom":
                self.assertEqual([V.parse_utf8(V.STD_SCHEMA_ATOMS[h]) for h in std[case["schema"]].slots],
                                 case["descriptors"], f"the standard {case['schema']} schema")

        def schema(descriptors: list[str]) -> tuple[V.Cell, dict[bytes, bytes]]:
            a: dict[bytes, bytes] = {}
            return V.Cell(V.H_META_SCHEMA, self._put_atom(a, V.atom_utf8("core/f42/schema")), V.H_EMPTY,
                          slots=tuple(self._put_atom(a, V.atom_utf8(d)) for d in descriptors)), a

        for case in doc["masks"]:
            sc, a = schema(case["descriptors"])
            self.assertEqual(V.schema_cell_mask(sc, a), case["mask"], case["descriptors"])
        for i, case in enumerate(doc["refs"]):
            if case["schema"] == "custom":
                sc, a = schema(case["descriptors"])
            else:
                sc, a = std[case["schema"]], dict(V.STD_SCHEMA_ATOMS)
            k = self._axiom(a, "core/known", "a cell the chain has")
            other = lambda j: V.sha256(b"no cell %d %d" % (i, j))  # noqa: E731
            slots = tuple(V.H_EMPTY if f == 0 else k.id if f == 1 else other(j) for j, f in enumerate(case["slots"]))
            payload = k.id if case["payload_cell"] else self._put_atom(a, V.atom_utf8("a payload"))
            inst = V.Cell(sc.id, self._put_atom(a, V.atom_utf8(f"core/i{i}")), payload, slots=slots)
            got = [pos for pos, _ in V.cell_refs(inst, {sc.id: sc, k.id: k}, a, False)]
            self.assertEqual(got, case["positions"], case)

    def test_83_a_kernel_build_answers_what_the_rules_answer(self) -> None:
        """The rules kernel decides the fold and Passes 1–2 (§4.3): a build of it (the one in kernel/, or, with
        MINDS_KERNEL_WASM, a mutant built by tools/run_mutants.py) gives every status the twin gives on a corpus of
        chains — relies, invalidation, supersession with loss, retirement, a decision with verdicts, a foreign scope
        admitted by an acceptance that needs its quorum — at every tip, and the real kernel's refusal codes on
        malformed inputs."""
        module = os.environ.get("MINDS_KERNEL_WASM")
        built = V.KernelRunner(V.H_LENS_KERNEL, Path(module) if module else None)
        real = V.KernelRunner(V.H_LENS_KERNEL)
        c0, s0 = self._genesis([self.pk1, self.pk2], 1, [self.pk1, self.pk2], 2, [self.sk1, self.sk2])
        a: dict[bytes, bytes] = {}
        A, B = self._axiom(a, "core/a", "A"), self._axiom(a, "core/b", "B")
        X = self._axiom(a, "core/x", "rests on A", relies=[A.id])
        Y = self._axiom(a, "core/y", "rests on X", relies=[X.id])
        G = V.Cell(V.H_SCHEMA["decision"], self._put_atom(a, V.atom_utf8("core/g")), self._put_atom(a, V.atom_utf8("g")),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, self._pol(a, 1, [self.pk1])))  # policies ≠ keys
        W = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8("core/g.w")), G.id, h_attests=self._hv(a, [G.id]),
                   slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(a, V.atom_utf8("w"))))
        cells = [A, B, X, Y, G, W]
        c1 = self._admit(a, cells, [V.Seal.sign(self.sk1, x.id, s0.id) for x in cells], c0)
        b: dict[bytes, bytes] = {}
        fb = self._scope_cell(b, "peerB", "peerB", (1, [self.pk_peer]))
        fx = self._axiom(b, "peerB/x", "a peerB fact")
        acc = V.Cell(h_schema=V.H_SCHEMA["acceptance"], h_slot_name=self._put_atom(b, V.atom_utf8("core/acc")),
                     h_payload=fx.id, slots=(self._put_atom(b, V.atom_utf8("peerB")), fb.id))
        B2 = self._axiom(b, "core/b", "B, superseded", supersedes=[B.id])
        R = self._axiom(b, "core/retire.y", "retires Y", retires=[Y.id])
        I = self._axiom(b, "core/invalidate.a", "invalidates A", invalidates=[A.id])
        c2 = self._admit(b, [fb, fx, acc, B2, R, I],
                         [V.Seal.sign(self.sk_peer, fb.id, fb.id), V.Seal.sign(self.sk_peer, fx.id, fb.id),
                          V.Seal.sign(self.sk1, acc.id, s0.id), V.Seal.sign(self.sk2, acc.id, s0.id),
                          V.Seal.sign(self.sk1, B2.id, s0.id), V.Seal.sign(self.sk1, R.id, s0.id),
                          V.Seal.sign(self.sk1, I.id, s0.id)], c1)
        # one member rotates the other out, alone: v1 asks only the admission quorum (§3 check 1)
        r: dict[bytes, bytes] = {}
        s1 = self._scope_cell(r, "core", "pk1 alone", (1, [self.pk1]), h_supersedes=self._hv(r, [s0.id]),
                              h_loss=self._put_atom(r, V.atom_utf8("pk2 removed")))
        c3 = self._admit(r, [s1], [V.Seal.sign(self.sk1, s1.id, s0.id)], c2)
        try:
            for tip in (c0, c1, c2, c3):
                lens = self.repo.lens("core", at=tip)
                try:
                    got = built.statuses(lens)
                except V.KernelRefusal as e:
                    self.fail(f"the build refuses the chain at {tip[:12]}: {e}")
                for cid, bits in got.items():
                    for name, val in bits.items():
                        self.assertEqual(val, lens[name][cid], f"{name} of {cid.hex()[:12]} at {tip[:12]}")
            ki = self.repo.lens("core", at=c2)["kernel_input"]
            for bad in (b"", ki[:3], b"\0\0\0\0" + ki[4:], ki[:-1], ki + b"\0"):
                outcome = []
                for runner in (real, built):
                    try:
                        outcome.append(runner.run(bad).hex())
                    except V.KernelRefusal as e:
                        outcome.append(f"E{e.code}")
                self.assertEqual(outcome[1], outcome[0], f"on {len(bad)} malformed bytes")
            self.assertTrue(self.repo.lens("core", at=c2)["accepted"][fx.id], "the corpus reaches an acceptance quorum")
        finally:
            built.close()
            real.close()

    def _nobody_wrote_a_standard_schema(self, rules: bytes, variable: str) -> None:
        """In the scope named `core` a standard schema is a local cell, and a roster key may seal it in genesis. That
        makes the key nobody's author: under a quorum of two its retirement of the schema alone is not authorized, by
        the gate's kernel (or the build `variable` names), by the twin, and by the model's own fold, which until
        2026-12-25 read §4.1 by the letter and gave such a schema InitialEndorsers."""
        import test_vars1_props as PROPS
        schema = V.H_SCHEMA["checkpoint"]
        a = dict(V.STD_SCHEMA_ATOMS)
        a[rules] = V.RULES_ATOMS[rules]
        pol = self._pol(a, 2, [self.pk1, self.pk2])
        s0 = V.Cell(h_schema=V.H_SCHEMA["scope"], h_slot_name=self._put_atom(a, V.atom_utf8("core/SCOPE")),
                    h_payload=self._put_atom(a, V.atom_utf8("core")), slots=(pol, pol, rules))
        c0 = self.repo.build_candidate_commit("core", a, [*V.STD_SCHEMAS.values(), s0],
                                              [V.Seal.sign(self.sk1, s0.id, s0.id), V.Seal.sign(self.sk2, s0.id, s0.id),
                                               V.Seal.sign(self.sk1, schema, s0.id)], parent_commit=None)
        self.repo.admit_and_advance("core", c0, expected_old=None)
        module = os.environ.get(variable)
        built = V.KernelRunner(rules, Path(module) if module else None)
        self.addCleanup(built.close)
        b: dict[bytes, bytes] = {}
        r = self._axiom(b, "core/retire", "retires a standard schema", retires=[schema])
        tip = c0
        for atoms, cells, key, retired in ((b, [r], self.sk1, False), ({}, [], self.sk2, True)):
            tip = self._admit(atoms, cells, [V.Seal.sign(key, r.id, s0.id)], tip)
            lens = self.repo.lens("core", at=tip)
            self.assertEqual(lens["retired"][schema], retired, "the lens")
            self.assertEqual(built.statuses(lens)[schema]["retired"], retired, "the build")
            self.assertNotIn(schema, lens["initial_endorsers"])
            if not (PROPS.FOLD_BIN.exists() and PROPS.EXEC_BIN.exists()):
                self.assertNotEqual(os.environ.get("MINDS_REQUIRE_LEAN"), "1", "vars1fold and vars1exec are not built")
                continue
            self.assertEqual(PROPS.lean_checks(lens["kernel_input"], built.run(lens["kernel_input"]), lens), [])

    def test_160_nobody_is_the_author_of_a_standard_schema_under_v1(self) -> None:
        self._nobody_wrote_a_standard_schema(V.H_LENS_KERNEL, "MINDS_KERNEL_WASM")

    def test_161_nobody_is_the_author_of_a_standard_schema_under_v2(self) -> None:
        self._nobody_wrote_a_standard_schema(V.H_LENS_KERNEL_V2, "MINDS_KERNEL2_WASM")

    def _hash_decides_an_endorsement(self, scope: str, rules: bytes) -> dict:
        """A genesis of `scope` under `rules`, then a local decision `d` (evaluator policy 2-of-{A, B}) and a foreign
        ATTESTED verdict `w` on it of origin peerF, sealed by A under the peerF scope SF1 and by B under SF2. One
        acceptance admits `w` under SF1, another a newer peerF contract `x` under SF2, whose `expected_outcome` (a
        `hash`) holds w's id. Read as v1 reads it, that hash is a reference: `x` passes SF2 on to `w`, B's seal counts
        and `d` settles. Read as v2 types it, it is a value: only A's seal counts. Then a projection of that tip. A and
        B are in the scope's admission roster, as an evaluator policy's keys must be (§3)."""
        skA, skB = self.sk_peer, b"\x04" * 32
        pkA, pkB = self.pk_peer, V.ed25519_pubkey(skB)
        atoms = dict(V.STD_SCHEMA_ATOMS)
        if rules != V.H_LENS_KERNEL:
            atoms[rules] = V.RULES_ATOMS[rules]
        pol = self._pol(atoms, 1, [self.pk1])
        roster = self._pol(atoms, 1, [self.pk1, pkA, pkB])  # an evaluator policy names keys of the roster
        s0 = V.Cell(V.H_SCHEMA["scope"], self._put_atom(atoms, V.atom_utf8(f"{scope}/SCOPE")),
                    self._put_atom(atoms, V.atom_utf8(scope)), slots=(roster, pol, rules))
        c0 = self.repo.build_candidate_commit(scope, atoms, [*V.STD_SCHEMAS.values(), s0],
                                              [V.Seal.sign(self.sk1, s0.id, s0.id)], parent_commit=None)
        self.repo.admit_and_advance(scope, c0, expected_old=None)
        a: dict[bytes, bytes] = {}
        sf1 = self._scope_cell(a, "peerF", "peerF one", (1, [pkA]))
        sf2 = self._scope_cell(a, "peerF", "peerF two", (1, [pkB]))
        d = V.Cell(V.H_SCHEMA["decision"], self._put_atom(a, V.atom_utf8(f"{scope}/d")),
                   self._put_atom(a, V.atom_utf8("d")),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, self._pol(a, 2, [pkA, pkB])))
        w = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(a, V.atom_utf8("peerF/d.w")), d.id,
                   h_attests=self._hv(a, [d.id]),
                   slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(a, V.atom_utf8("peerF-checker"))))
        accept = lambda name, target, sf: V.Cell(  # noqa: E731
            V.H_SCHEMA["acceptance"], self._put_atom(a, V.atom_utf8(f"{scope}/{name}")), target.id,
            slots=(self._put_atom(a, V.atom_utf8("peerF")), sf.id))
        a1 = accept("accept.w", w, sf1)
        # x relies on a1, so x follows w in the input's order under either reading (a local cell passes nothing on)
        x = V.Cell(V.H_SCHEMA["contract"], self._put_atom(a, V.atom_utf8("peerF/x")),
                   self._put_atom(a, V.atom_utf8("x")), h_relies=self._hv(a, [a1.id]),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, w.id, V.H_EMPTY))
        a2 = accept("accept.x", x, sf2)
        seals = [V.Seal.sign(skA, sf1.id, sf1.id), V.Seal.sign(skB, sf2.id, sf2.id), V.Seal.sign(self.sk1, d.id, s0.id),
                 V.Seal.sign(skA, w.id, sf1.id), V.Seal.sign(skB, w.id, sf2.id), V.Seal.sign(skB, x.id, sf2.id),
                 V.Seal.sign(self.sk1, a1.id, s0.id), V.Seal.sign(self.sk1, a2.id, s0.id)]
        c1 = self.repo.build_candidate_commit(scope, a, [sf1, sf2, d, w, x, a1, a2], seals, parent_commit=c0)
        self.repo.admit_and_advance(scope, c1, expected_old=c0)
        h_in, h_state = self.repo.projection_digests(scope, c1)
        pa: dict[bytes, bytes] = {}
        p = V.Cell(V.H_SCHEMA["projection"], self._put_atom(pa, V.atom_utf8(f"{scope}/p")), V.H_EMPTY,
                   slots=(self._put_atom(pa, V.atom_utf8(c1)), rules, h_in, h_state, pol))
        c2 = self.repo.build_candidate_commit(scope, pa, [p], [V.Seal.sign(self.sk1, p.id, s0.id)], parent_commit=c1)
        self.repo.admit_and_advance(scope, c2, expected_old=c1)
        return {"tip": c1, "d": d, "w": w, "x": x, "p": p, "A": pkA, "B": pkB}

    def test_90_the_offline_verifier_reads_every_rules_identity_the_host_implements(self) -> None:
        """Roadmap G4, O4c: the offline verifier reads projections and attestations under v1, v1b and v2, each input in
        its rules' encoding, and recomputes Pass 3 as the lens does: where a `hash` that v1 reads as a reference and v2
        as a value decides a foreign endorsement, the lens, `vars1.py` and the standalone file agree under each rules.
        The host refuses to load rules the verifier does not read in their encoding; a v2 input whose reference list
        names a cell its position does not hold is refused, and so is an input in the other encoding."""
        V.check_offline_reads(V.RULES)
        for extra, why in (({b"\x01" * 32: V.Rules(Path("x.wasm"), "v1")}, "rules the verifier does not know"),
                           ({V.H_LENS_KERNEL_V2: V.Rules(V.KERNEL2_DIR / "lens2.wasm", "v1")}, "in another encoding")):
            with self.assertRaisesRegex(RuntimeError, "does not read the rules", msg=why):
                V.check_offline_reads({**V.RULES, **extra})

        fresh_tmp = tempfile.TemporaryDirectory()
        self.addCleanup(fresh_tmp.cleanup)
        fresh = Path(fresh_tmp.name)
        (fresh / "minds_verify.py").write_bytes((ROOT_DIR / "verify" / "minds_verify.py").read_bytes())

        def offline(bundle):
            (fresh / "bundle.json").write_text(json.dumps(bundle))
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", "inspect-attestation", "bundle.json"],
                                 cwd=fresh, env={"PATH": "/usr/bin:/bin"}, capture_output=True, text=True)
            return json.loads(out.stdout) if out.returncode in (0, 1) else out.stderr

        made = {}
        for scope, rules, settles in (("one", V.H_LENS_KERNEL, True), ("oneb", V.H_LENS_KERNEL_V1B, True),
                                      ("two", V.H_LENS_KERNEL_V2, False)):
            f = made[scope] = self._hash_decides_an_endorsement(scope, rules)
            lens = self.repo.lens(scope, at=f["tip"])
            self.assertEqual(lens["rules"], rules)
            self.assertTrue(lens["active"][f["w"].id] and not lens["stale"][f["w"].id], f"{scope}: w is live")
            self.assertEqual(lens["settled"][f["d"].id], settles, f"{scope}: the hash decides B's endorsement")
            b = json.loads(json.dumps(V.export_attestation(self.repo, scope, f["d"].id, f["p"].id)))
            r = V.verify_attestation(b)
            self.assertEqual((r["rules_status"], r["evidence"], r["attested_at_tip"], r["accepted"]),
                             ("known", "complete_at_tip", settles, settles), scope)
            self.assertEqual(r["endorsers_at_tip"], sorted(k.hex() for k in ([f["A"], f["B"]] if settles else [f["A"]])))
            self.assertEqual(r["explain"]["rules"]["encoding"], "v2" if rules == V.H_LENS_KERNEL_V2 else "v1")
            inspected = {**{k: v for k, v in r.items() if k != "accepted"}, "accepted_under_own_policy": r["accepted"]}
            self.assertEqual(offline(b), inspected, f"{scope}: the standalone file reads it alone, as vars1.py does")

        # A v2 input listing a reference its cell does not hold: x's tier slot "names" w
        two = made["two"]
        bundle = V.export_attestation(self.repo, "two", two["d"].id, two["p"].id)
        proj = bundle["projection"]

        def witnessed(kernel_input: bytes, of: dict = bundle) -> dict:
            """The attestation bundle `of` with `kernel_input` for its projection's input, re-projected and sealed."""
            cell = V.Cell.decode(bytes.fromhex(of["projection"]["cell"]))
            other = dataclasses.replace(cell, slots=(*cell.slots[:2], V.sha256(kernel_input), *cell.slots[3:]))
            ctx = V.Seal.decode(bytes.fromhex(of["projection"]["seals"][0])).h_scope_ctx
            return dict(of, projection=dict(of["projection"], cell=other.encode().hex(), input=kernel_input.hex(),
                                            seals=[V.Seal.sign(self.sk1, other.id, ctx).encode().hex()]))

        self.assertFalse(V.verify_attestation(witnessed(bytes.fromhex(proj["input"])))["attested_at_tip"])
        deltas = self.repo.chain_deltas(self.repo.commit_chain(two["tip"]))
        real = V.cell_refs
        try:
            V.cell_refs = lambda c, cells, atoms, v1: real(c, cells, atoms, v1) + (
                [(1, two["w"].id)] if c.id == two["x"].id else [])
            forged = V.kernel_facts("two", deltas)[0]
        finally:
            V.cell_refs = real
        with self.assertRaisesRegex(V.VarsError, "lists a reference its cell does not hold"):
            V.verify_attestation(witnessed(forged))
        # An input in the other encoding than its rules read
        with self.assertRaisesRegex(V.VarsError, "not in the v2 encoding"):
            V.verify_attestation(witnessed(V.kernel_facts("two", deltas, V.H_LENS_KERNEL)[0]))
        one = V.export_attestation(self.repo, "one", made["one"]["d"].id, made["one"]["p"].id)
        deltas1 = self.repo.chain_deltas(self.repo.commit_chain(made["one"]["tip"]))
        with self.assertRaises(V.VarsError):
            V.verify_attestation(witnessed(V.kernel_facts("one", deltas1, V.H_LENS_KERNEL_V2)[0], one))

    def _rewitnessed(self, bundle: dict, kernel_input: bytes | None = None, output: bytes | None = None) -> dict:
        """The attestation bundle with another input or output for its projection, re-projected with their digests
        and sealed again by the projection's witness (sk1): what a witness who vouches for wrong data hands out."""
        proj = bundle["projection"]
        kernel_input = bytes.fromhex(proj["input"]) if kernel_input is None else kernel_input
        output = bytes.fromhex(proj["output"]) if output is None else output
        cell = V.Cell.decode(bytes.fromhex(proj["cell"]))
        other = dataclasses.replace(cell, slots=(*cell.slots[:2], V.sha256(kernel_input), V.sha256(output),
                                                 cell.slots[4]))
        ctx = V.Seal.decode(bytes.fromhex(proj["seals"][0])).h_scope_ctx
        return dict(bundle, projection=dict(proj, cell=other.encode().hex(), input=kernel_input.hex(),
                                            output=output.hex(),
                                            seals=[V.Seal.sign(self.sk1, other.id, ctx).encode().hex()]))

    def test_91_a_reader_who_runs_the_rules_checks_what_the_witnesses_vouch_for(self) -> None:
        """Codex's countervector (review of PR #22): a v2 input listing an untyped reference whose value is right,
        re-projected and sealed by the witness, is accepted offline, since the verifier takes the kernel's output on
        the witnesses' word (`kernel: "witnessed"`). A reader who supplies the rules module (`--kernel`, the file
        whose SHA-256 is the projection's rules) has it run on the input under Node: the honest bundle is
        `verified_here` under v1 and v2; the forged input is refused as the rules refuse it (E-6); another output is
        refused; a module of other rules, a missing Node or a run past its time leaves `witnessed` with the reason;
        and `verify-*` with `--kernel` exits 0 only when the output was checked here."""
        made = {scope: self._hash_decides_an_endorsement(scope, rules)
                for scope, rules in (("one", V.H_LENS_KERNEL), ("two", V.H_LENS_KERNEL_V2))}
        bundle = {s: json.loads(json.dumps(V.export_attestation(self.repo, s, f["d"].id, f["p"].id)))
                  for s, f in made.items()}
        for scope, module in (("one", V.KERNEL_ATOM), ("two", V.KERNEL2_ATOM)):
            self.assertEqual(V.verify_attestation(bundle[scope])["kernel"], "witnessed")
            r = V.verify_attestation(bundle[scope], kernels=[module])
            self.assertEqual((r["kernel"], r["explain"]["projection"]["kernel"]["reason"]), ("verified_here", None))
            self.assertEqual(r["accepted"], scope == "one", "running the rules changes no verdict on honest data")
        try:
            other = V.verify_attestation(bundle["two"], kernels=[V.KERNEL_ATOM])["explain"]["projection"]["kernel"]
        except V.VarsError as e:
            self.fail(f"a module of other rules was run on the input: {e}")
        self.assertEqual((other["status"], other["module"]), ("witnessed", None), "a module of other rules is not run")

        # The countervector: x's `hash` slot (position 3) listed as a reference; its value really is w's id
        two = made["two"]
        deltas = self.repo.chain_deltas(self.repo.commit_chain(two["tip"]))
        real = V.cell_refs
        try:
            V.cell_refs = lambda c, cells, atoms, v1: real(c, cells, atoms, v1) + (
                [(3, two["w"].id)] if c.id == two["x"].id else [])
            forged = V.kernel_facts("two", deltas)[0]
        finally:
            V.cell_refs = real
        lying = self._rewitnessed(bundle["two"], kernel_input=forged)
        r = V.verify_attestation(lying)
        self.assertEqual((r["attested_at_tip"], r["accepted"], r["kernel"]), (True, True, "witnessed"),
                         "on the witnesses' word the forged input is accepted: the boundary PR #22 names")
        with self.assertRaisesRegex(V.VarsError, r"rules refuse its input \(E-6\)"):
            V.verify_attestation(lying, kernels=[V.KERNEL2_ATOM])
        # Another output for the honest input: a status byte flipped
        out = bytearray.fromhex(bundle["two"]["projection"]["output"])
        out[4] ^= 1
        self.assertEqual(V.verify_attestation(self._rewitnessed(bundle["two"], output=bytes(out)))["kernel"],
                         "witnessed")
        with self.assertRaisesRegex(V.VarsError, "another output than the bundle's"):
            V.verify_attestation(self._rewitnessed(bundle["two"], output=bytes(out)), kernels=[V.KERNEL2_ATOM])
        # A run that cannot be made says why, and claims nothing
        late = V.verify_attestation(bundle["two"], kernels=[V.KERNEL2_ATOM], timeout=0.001)
        self.assertEqual(late["kernel"], "witnessed")
        self.assertIn("outlasted", late["explain"]["projection"]["kernel"]["reason"])

        # The standalone file and its exit codes, with and without Node on PATH
        fresh_tmp = tempfile.TemporaryDirectory()
        self.addCleanup(fresh_tmp.cleanup)
        fresh = Path(fresh_tmp.name)
        (fresh / "minds_verify.py").write_bytes((ROOT_DIR / "verify" / "minds_verify.py").read_bytes())
        (fresh / "lens.wasm").write_bytes(V.KERNEL_ATOM)
        (fresh / "lens2.wasm").write_bytes(V.KERNEL2_ATOM)
        (fresh / "bundle.json").write_text(json.dumps(bundle["two"]["projection"]))
        node_dir = str(Path(shutil.which("node")).parent)

        def offline(path: str, *args: str):
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", "verify-projection", "bundle.json",
                                  "--require", self.pk1.hex(), *args], cwd=fresh, env={"PATH": path},
                                 capture_output=True, text=True)
            return out.returncode, json.loads(out.stdout)["explain"]["kernel"] if out.returncode in (0, 1) else out.stderr

        with_node, no_node = node_dir, str(fresh / "no-bin")  # PATH is read for `node` alone
        self.assertEqual(offline(with_node)[0], 0, "without --kernel the witnesses' word is what verify asks")
        code, k = offline(with_node, "--kernel", "lens2.wasm")
        self.assertEqual((code, k["status"]), (0, "verified_here"))
        code, k = offline(with_node, "--kernel", "lens.wasm")
        self.assertEqual((code, k["status"]), (1, "witnessed"), "asked to run the rules, it could not: not verified")
        code, k = offline(no_node, "--kernel", "lens2.wasm")
        self.assertEqual((code, k["status"], k["reason"]), (1, "witnessed", "node is not on PATH"))

        # Codex review of PR #24. P24-F1: startup code the reader's environment hands Node (NODE_OPTIONS --require)
        # would run beside the module; a preload that prints the bundle's wrong output must not verify it
        wrong = self._rewitnessed(bundle["two"], output=bytes(out))
        (fresh / "wrong.json").write_text(json.dumps(wrong["projection"]))
        (fresh / "preload.cjs").write_text("const w = process.stdout.write.bind(process.stdout);\n"
                                           f"process.stdout.write = () => w('{bytes(out).hex()}\\n');\n")
        got = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", "verify-projection", "wrong.json",
                              "--require", self.pk1.hex(), "--kernel", "lens2.wasm"], cwd=fresh, capture_output=True,
                             text=True, env={"PATH": node_dir, "NODE_OPTIONS": f"--require={fresh / 'preload.cjs'}"})
        self.assertEqual(got.returncode, 2, f"a preload decided the run: {got.stdout[-300:]}")
        self.assertIn("another output than the bundle's", got.stderr)

        def refused(call, why: str, what: str) -> None:
            try:
                call()
            except V.VarsError as e:
                self.assertIn(why, str(e), what)
            except Exception as e:  # noqa: BLE001
                self.fail(f"{what}: crashed with {type(e).__name__}: {e}")
            else:
                self.fail(f"{what}: read as if well formed")

        # P24-F2: an output naming a scope past its input is refused, not an IndexError; with --kernel the run
        # compares the raw bytes first; Pass 3 bounds the index too
        bad = bytearray.fromhex(bundle["two"]["projection"]["output"])
        bad[:4] = b"\xff\xff\xff\xff"
        badb = self._rewitnessed(bundle["two"], output=bytes(bad))
        refused(lambda: V.verify_attestation(badb), "names a scope outside its input", "without --kernel")
        refused(lambda: V.verify_attestation(badb, kernels=[V.KERNEL2_ATOM]), "another output than the bundle's",
                "with --kernel")
        ki = V.parse_kernel_input(bytes.fromhex(bundle["two"]["projection"]["input"]), "v2")
        di = next(i for i, c in enumerate(ki["cells"]) if c["id"] == two["d"].id)
        refused(lambda: V.pass3_at_tip(ki, bytes(bad), di), "names a scope outside its input", "Pass 3")

        # P24-F3: a reply other than the driver's, or a node that does not start, is not_run, never an exception
        fakebin = fresh / "fakebin"
        fakebin.mkdir()
        fake = fakebin / "node"
        for script, reply, want in ((True, b"a startup note\n", "not_run"), (True, b"E-x\n", "not_run"),
                                    (True, b"abc\n", "not_run"), (True, b"00ff\n00ff\n", "not_run"),
                                    (True, b"E-6", "not_run"), (True, b"E-6\n", "refusal"), (True, b"00ff\n", "output"),
                                    (False, b"", "not_run")):
            (fakebin / "reply").write_bytes(reply)
            fake.write_text(f"#!/bin/sh\nexec /bin/cat {fakebin / 'reply'}\n" if script else "not a program\n")
            fake.chmod(0o755)
            with unittest.mock.patch.dict(os.environ, {"PATH": str(fakebin)}):
                try:
                    how, _ = V._MV.run_rules(V.KERNEL2_ATOM, b"\x00")
                except Exception as e:  # noqa: BLE001
                    self.fail(f"a reply {reply!r} raised {type(e).__name__}: {e}")
            self.assertEqual(how, want, reply)

    def test_92_a_later_change_keeps_an_earlier_refusal_not_its_code(self) -> None:
        """(d) keeps what an earlier hardening or tightening established, not its accidents (Monday review F46): its
        input is still refused within its budget, with any code. After the hardening v1 -> v1b, v1b' (v1b's bytes and
        a custom section, the same output over the chain) whose metered run is the test's: one that refuses the
        fuzzer's input with another code is admitted as an equivalent change; one that refuses it only with more
        steps than the hardening's budget is refused, and so is one that gives it an output."""
        inp = self._fuzz_counterexample()
        c1, s0 = self._core()
        cand, s1, _ = self._change("hardening", "core", c1, s0, V.H_LENS_KERNEL_V1B, label="v1b", inp=inp)
        self.repo.admit_and_advance("core", cand, expected_old=c1)
        raw = V.KERNEL1B_ATOM + b"\x00\x0b\x05minds" + b"other"
        path = Path(self.tmp.name) / "lens1b-other.wasm"
        path.write_bytes(raw)
        h = V.sha256(raw)
        self._register_rules(h, V.Rules(path, "v1", frozenset({-7})), raw)
        self.addCleanup(V._METERED.pop, h, None)

        class Metered:  # the successor's run on the hardening's input, as `gives` says for a budget
            def __init__(self, gives) -> None:
                self.gives = gives

            def run(self, kernel_input: bytes, budget: int) -> V.RulesResult:
                return self.gives(budget)

        attempt = lambda: self._change("equivalent", "core", cand, s1, h, label="v1b-other")[0]  # noqa: E731
        V._METERED[h] = Metered(lambda b: V.RulesResult("refusal", code=-9) if b > self.BUDGET else V.RulesResult("exhausted"))
        self._gate_refuses(r"\(d\): the earlier rules change [0-9a-f]{12} is undone: the new rules no longer refuse its "
                           r"input within its budget \(they give exhausted; it was refused with E-7\)", "core", attempt(), cand)
        V._METERED[h] = Metered(lambda b: V.RulesResult("output", output=b"\x00"))
        self._gate_refuses(r"\(d\): the earlier rules change [0-9a-f]{12} is undone: the new rules no longer refuse its "
                           r"input within its budget \(they give output", "core", attempt(), cand)
        V._METERED[h] = Metered(lambda b: V.RulesResult("refusal", code=-9))
        cand2, s2, _ = self._change("equivalent", "core", cand, s1, h, label="v1b-other")
        try:
            self.repo.admit_and_advance("core", cand2, expected_old=cand)
        except V.VarsError as e:
            self.fail(f"a successor refusing the hardening's input with another code was refused: {e}")
        a: dict[bytes, bytes] = {}
        self._commit("core", cand2, s2, a, [self._axiom(a, "core/after", "after the change")])
        self.assertEqual(self.repo.lens("core")["rules"], h)

    def test_93_a_witness_verifies_every_release_that_waits_for_its_key(self) -> None:
        """`witness` (the GitHub Actions member, .github/workflows/witness.yml): a key on the roster verifies every
        release that waits for its verdict, and only those. A release before the key joined does not wait for it; a
        release it attested, or found INVALID, waits no longer; a key not on the roster has nothing to do. Its
        verdicts settle what they should, as `status` reads them."""
        mc = self._minds_chain()
        sk, skw = b"\x07" * 32, b"\x0a" * 32
        pkw = V.ed25519_pubkey(skw)
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r0 = mc.release(self.repo_path, sk, "a" * 40, ["test_vars1 OK"])
        self.assertEqual(mc.witness(self.repo_path, skw, "github-actions", checks=lambda *a, **kw: self.fail("ran")), [],
                         "a key not on the roster has nothing to do")
        mc.join(self.repo_path, sk, pkw, "github-actions")
        _, r1 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])
        _, r2 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])
        self.assertEqual(mc.awaiting(self.repo_path, pkw), [r1["decision"], r2["decision"]],
                         "the releases after the join wait for the new key, the one before it does not")
        self.assertEqual(mc.awaiting(self.repo_path, V.ed25519_pubkey(sk)), [], "the maintainer has answered all")
        ran = []

        def checks(repo_dir, sha, rules, **kw):
            ran.append(sha)
            return ["test_vars1 OK"], True
        done = mc.witness(self.repo_path, skw, "github-actions", checks=checks)
        self.assertEqual([(x["decision"], x["verdict"]) for x in done],
                         [(r1["decision"].hex(), "ATTESTED"), (r2["decision"].hex(), "ATTESTED")])
        self.assertEqual(ran, ["b" * 40, "c" * 40])
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][r1["decision"]] and lens["settled"][r2["decision"]])
        self.assertEqual(mc.witness(self.repo_path, skw, "github-actions", checks=lambda *a, **kw: self.fail("ran")), [],
                         "an attested release waits no longer")

        _, r3 = mc.release(self.repo_path, sk, "d" * 40, ["test_vars1 OK"])
        done = mc.witness(self.repo_path, skw, "github-actions", checks=lambda *a, **kw: (["test_vars1 FAILED"], False))
        self.assertEqual([(x["decision"], x["verdict"]) for x in done], [(r3["decision"].hex(), "INVALID")])
        self.assertFalse(repo.lens("minds")["settled"][r3["decision"]])
        self.assertEqual(mc.awaiting(self.repo_path, pkw), [], "an INVALID is an answer")
        row = next(r for r in mc.status(self.repo_path)["releases"] if r["id"] == r3["decision"].hex())
        self.assertEqual((row["invalid_by"], row["awaiting"]), ([pkw.hex()], []))

    def test_94_a_withdrawn_answer_does_not_stop_the_witness(self) -> None:
        """A member's answer superseded by NOT_ASSESSED leaves the release waiting for it in Pass 3 (test 79), but
        `verify-release` would make the same verdict again, whose id the chain has (Codex, finding 83a5c151 on PR
        #36). `witness` leaves such a release to the member (ANSWERED_BEFORE), and verifies every other release
        waiting for it, whatever their order; the withdrawn release stays unsettled."""
        import dataclasses
        mc = self._minds_chain()
        sk, skw = b"\x07" * 32, b"\x08" * 32
        pkw = V.ed25519_pubkey(skw)
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, pkw, "github-actions")
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        checks = lambda *a, **kw: (["x OK"], True)  # noqa: E731
        self.assertEqual([x["verdict"] for x in mc.witness(self.repo_path, skw, "github-actions", checks=checks)],
                         ["ATTESTED"])
        repo = V.GitVarsRepo(self.repo_path)
        tip = repo.ref_commit("minds")
        atoms, cells, _ = repo.read_cas_tree(tip)
        old = next(c for c in cells.values() if c.h_schema == V.H_SCHEMA["verdict"] and c.h_payload == r1["decision"]
                   and V.parse_utf8(atoms[c.slots[2]]) == "github-actions")
        new: dict[bytes, bytes] = {}
        withdrawn = dataclasses.replace(old, h_supersedes=mc._put(new, V.atom_hvec([old.id])),
                                        h_loss=mc._put(new, V.atom_utf8("withdrawn")),
                                        slots=(V.H_EMPTY, V.H_NOT_ASSESSED, old.slots[2]))
        cand = repo.build_candidate_commit("minds", new, [withdrawn],
                                           [V.Seal.sign(skw, withdrawn.id, mc.governing_scope(repo))], parent_commit=tip)
        repo.admit_and_advance("minds", cand, expected_old=tip)
        self.assertIn(r1["decision"], mc.awaiting(self.repo_path, pkw), "Pass 3 waits for the withdrawn answer")
        fresh = [mc.release(self.repo_path, sk, str(n) * 40, ["x OK"])[1]["decision"] for n in range(2, 6)]
        pending = mc.awaiting(self.repo_path, pkw)
        self.assertTrue(any(pending.index(d) > pending.index(r1["decision"]) for d in fresh),
                        "some fresh release comes after the withdrawn one")
        try:
            done = mc.witness(self.repo_path, skw, "github-actions", checks=checks)
        except V.VarsError as e:
            self.fail(f"a withdrawn answer stopped the witness: {e}")
        got = {bytes.fromhex(x["decision"]): x["verdict"] for x in done}
        self.assertEqual(got, {**{d: "ATTESTED" for d in fresh}, r1["decision"]: "ANSWERED_BEFORE"})
        lens = repo.lens("minds")
        self.assertTrue(all(lens["settled"][d] for d in fresh))
        self.assertFalse(lens["settled"][r1["decision"]], "the member's withdrawal stands")
        self.assertEqual([x["verdict"] for x in mc.witness(self.repo_path, skw, "github-actions", checks=checks)],
                         ["ANSWERED_BEFORE"], "a later run leaves it to the member again, and does nothing else")

    def test_95_a_verdict_that_attests_nothing_is_no_answer(self) -> None:
        """Only an answer is left to its member: a verdict of this key whose attests name the release. A verdict
        that names the release as its payload and attests nothing (Pass 3 counts it for no one, test 79) is no
        answer, and `witness` verifies the release (Codex, finding 37972d20 on PR #36)."""
        mc = self._minds_chain()
        sk, skw = b"\x07" * 32, b"\x08" * 32
        pkw = V.ed25519_pubkey(skw)
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, pkw, "github-actions")
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        repo = V.GitVarsRepo(self.repo_path)
        tip = repo.ref_commit("minds")
        a: dict[bytes, bytes] = {}
        nothing = V.Cell(V.H_SCHEMA["verdict"], mc._put(a, V.atom_utf8("minds/no-attests")), r1["decision"],
                         slots=(V.H_EMPTY, V.H_ATTESTED, mc._put(a, V.atom_utf8("github-actions"))))
        cand = repo.build_candidate_commit("minds", a, [nothing],
                                           [V.Seal.sign(skw, nothing.id, mc.governing_scope(repo))], parent_commit=tip)
        repo.admit_and_advance("minds", cand, expected_old=tip)
        self.assertIn(r1["decision"], mc.awaiting(self.repo_path, pkw), "a verdict attesting nothing answers nothing")
        ran = []

        def checks(repo_dir, sha, rules, **kw):
            ran.append(sha)
            return ["x OK"], True
        done = mc.witness(self.repo_path, skw, "github-actions", checks=checks)
        self.assertEqual([(x["decision"], x["verdict"]) for x in done], [(r1["decision"].hex(), "ATTESTED")])
        self.assertEqual(ran, ["a" * 40])
        self.assertTrue(repo.lens("minds")["settled"][r1["decision"]])

    def test_96_a_release_is_verified_against_the_chain_as_it_was_recorded(self) -> None:
        """`verify-release` reruns a release's checks against the chain as it stood when the release was recorded:
        test 25 compares README's keys with the roster the checks read, so a member who joined since must not be on
        it, or every member still to verify an older release would record INVALID. `release` reads the chain as it
        is. Either way the repository's own chain ref and checkout are untouched."""
        mc = self._minds_chain()
        work = Path(self.tmp.name) / "proj" / "minds"
        work.mkdir(parents=True)
        g = lambda *a: subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, check=True).stdout.strip()
        g("init", "-q", "-b", "main")
        (work / "f").write_text("one")
        g("add", "f")
        g("commit", "-q", "-m", "one")
        sha = g("rev-parse", "HEAD")
        sk, skw = b"\x07" * 32, b"\x0a" * 32
        pk, pkw = V.ed25519_pubkey(sk), V.ed25519_pubkey(skw)
        mc.init(work, sk)
        _, r0 = mc.release(work, sk, sha, ["spy OK"])
        mc.join(work, sk, pkw, "github-actions")
        live = V.GitVarsRepo(work).ref_commit(mc.SCOPE)
        seen = []

        def spy(root, rules, python=None):
            there = V.GitVarsRepo(root)
            seen.append((g("-C", str(root), "rev-parse", "HEAD"), there.ref_commit(mc.SCOPE) and mc.roster(there)))
            return ["spy OK"], True
        real, mc.run_checks = mc.run_checks, spy
        try:
            mc.verify_release(work, skw, r0["decision"], "github-actions")
            self.assertEqual(V.GitVarsRepo(work).commit_chain(V.GitVarsRepo(work).ref_commit(mc.SCOPE))[-2], live,
                             "the verdict follows the live chain")
            self.assertEqual(mc.checks_at(work, sha, V.H_LENS_KERNEL), (["spy OK"], True))
        finally:
            mc.run_checks = real
        self.assertEqual(seen, [(sha, [pk]), (sha, sorted([pk, pkw]))],
                         "verify-release reads the roster the release was recorded under; release reads today's")
        self.assertFalse((work / ".git" / "vars" / "verify" / sha[:12] / "minds").exists(), "the checkout is removed")
        self.assertEqual((g("status", "--porcelain"), (work / "f").read_text()), ("", "one"))

    def _evict_alone(self, c0: str, s0: V.Cell, rules: bytes, variable: str) -> None:
        """§4.1 latch 3: under its evaluator policy 2 of {pk1, pk2}, a provisional contract born sealed by both is
        superseded, or retired, by a cell sealed by one of them alone; one born sealed by pk1 alone is not superseded
        by a cell sealed by pk2 alone. `meets InitialEndorsers` was read as holding all of them by the witness spike's
        first test (experiments/witness), against the kernels. A build of the rules (the pinned one, or with
        `variable` a mutant built by tools/run_mutants.py) gives the twin's statuses."""
        a: dict[bytes, bytes] = {}
        pol = self._pol(a, 2, [self.pk1, self.pk2])
        x, r, y = (self._contract(a, f"core/{n}", V.H_PROVISIONAL, pol) for n in "xry")
        c1 = self._admit(a, [x, r, y], [V.Seal.sign(sk, c.id, s0.id) for c in (x, r) for sk in (self.sk1, self.sk2)]
                         + [V.Seal.sign(self.sk1, y.id, s0.id)], c0)
        a = {}
        x2 = self._contract(a, "core/x", V.H_PROVISIONAL, pol, supersedes=[x.id])
        z = self._axiom(a, "core/z", "r is withdrawn", retires=[r.id])
        y2 = self._contract(a, "core/y", V.H_PROVISIONAL, pol, supersedes=[y.id])
        self._admit(a, [x2, z, y2], [V.Seal.sign(self.sk1, x2.id, s0.id), V.Seal.sign(self.sk2, z.id, s0.id),
                                     V.Seal.sign(self.sk2, y2.id, s0.id)], c1)
        lens = self.repo.lens("core")
        self.assertTrue(lens["superseded"][x.id] and lens["active"][x2.id],
                        "pk1 alone, one of x's two initial endorsers, supersedes x")
        self.assertTrue(lens["retired"][r.id], "pk2 alone, one of r's two initial endorsers, retires r")
        self.assertFalse(lens["superseded"][y.id] or lens["active"][y2.id],
                         "pk2 is no initial endorser of y and alone does not meet its policy, 2 of 2")
        module = os.environ.get(variable)
        built = V.KernelRunner(rules, Path(module) if module else None)
        self.addCleanup(built.close)
        bits = built.statuses(lens)
        for c, b in ((x, "superseded"), (x2, "active"), (r, "retired"), (y, "superseded"), (y2, "active")):
            self.assertEqual(bits[c.id][b], lens[b][c.id], f"the build of the rules on {b} of {c.id.hex()[:12]}")

    def test_97_one_initial_endorser_alone_may_evict_under_v1(self) -> None:
        self._evict_alone(*self._genesis([self.pk1, self.pk2], 1, [self.pk1, self.pk2], 1, [self.sk1]),
                          V.H_LENS_KERNEL, "MINDS_KERNEL_WASM")

    def test_98_one_initial_endorser_alone_may_evict_under_v2(self) -> None:
        self._evict_alone(*self._v2_genesis()[:2], V.H_LENS_KERNEL_V2, "MINDS_KERNEL2_WASM")

    def test_99_a_bundle_reads_one_way_and_inspect_has_its_own_word(self) -> None:
        """Decisions 0008 and 0003 of open-ontologies. An object that names a key twice has two readings (Python keeps
        the last value, other readers the first), so such a bundle is refused, at the top and nested alike.
        `inspect-attestation`, which claims no trust, reports its acceptance as `accepted_under_own_policy`, never as
        `accepted`, the word of `verify-attestation`. A crash of the verifier exits 3, which no verdict uses."""
        mc = self._minds_chain()
        sk = b"\x07" * 32
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        att = V.export_attestation(repo, "minds", r1["decision"], r2["projection"])
        other = V.export_attestation(repo, "minds", r2["decision"], r2["projection"])["cell"]
        pk = V.ed25519_pubkey(sk).hex()
        path = Path(self.tmp.name) / "bundle.json"

        def cli(cmd, raw, *pins):
            path.write_bytes(raw)
            r = subprocess.run([sys.executable, str(ROOT_DIR / "vars1.py"), cmd, str(path),
                                *[x for k in pins for x in ("--require", k)]], capture_output=True, text=True)
            return r.returncode, (json.loads(r.stdout) if r.stdout else {})

        text = json.dumps(att)
        rc, out = cli("verify-attestation", text.encode(), pk)
        self.assertEqual((rc, out.get("accepted")), (0, True))
        rc, out = cli("inspect-attestation", text.encode())
        self.assertEqual((rc, out.get("accepted_under_own_policy"), "accepted" in out), (0, True, False))
        # another decision's cell first, this one's last: the last value alone would be accepted
        twice = text.replace('"cell": ', f'"cell": "{other}", "cell": ', 1)
        i = text.rindex('"cell": ')  # the projection's own cell, nested
        nested = text[:i] + f'"cell": "{"00" * 32}", ' + text[i:]
        # NaN and the infinities are not JSON, though Python's json reads them (Codex finding fb410499)
        constants = [(text[:-1] + f', "extra": {x}}}').encode()
                     for t in ("NaN", "Infinity", "-Infinity") for x in (t, f'{{"nested": {t}}}')]
        self.assertEqual(cli("verify-attestation", (text[:-1] + ', "extra": {"nested": 1.5}}').encode(), pk)[0], 0)
        # nested past the bound is refused, whatever the stack of the reader's interpreter holds (antigravity on #222)
        deep = [(text[:-1] + f', "extra": {"[" * n}{"]" * n}}}').encode() for n in (64, 250_000)]
        self.assertEqual(cli("verify-attestation", (text[:-1] + f', "extra": {"[" * 63}{"]" * 63}}}').encode(), pk)[0], 0)
        quoted = '"\\"\\\\' + "[" * 80 + '"'
        self.assertEqual(cli("verify-attestation", (text[:-1] + f', "extra": {quoted}}}').encode(), pk)[0], 0)
        # so is a whole number Python reads or refuses by its version: 4300 digits are its own bound
        long = [(text[:-1] + f', "extra": {{"n": {sign}{"9" * n}}}}}').encode() for sign in ("", "-") for n in (65, 4301)]
        self.assertEqual(cli("verify-attestation", (text[:-1] + f', "extra": [{"9" * 64}, -{"9" * 64}, 1.{"1" * 5000}]}}').encode(), pk)[0], 0)
        for raw in (twice.encode(), nested.encode(), b"\xff" + text.encode(), *constants, *deep, *long):
            for cmd, pins in (("verify-attestation", (pk,)), ("inspect-attestation", ())):
                self.assertEqual(cli(cmd, raw, *pins), (2, {}), (cmd, raw[:40]))
        # a crash of the verifier is no verdict: it exits 3, not 1
        path.write_text(text)
        with unittest.mock.patch.object(V._MV, "verify_attestation", side_effect=IndexError("a defect")), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(V._MV.main(["verify-attestation", str(path), "--require", pk]), 3)

    def test_100_release_checks_run_the_witness_checkers_where_the_commit_carries_them(self) -> None:
        """A release, and every member's verify-release, runs the witness checkers where the released commit carries
        them: vars1witness built, then the witness suite with the Lean checker and the chain required, as CI runs it.
        A commit from before them runs none of these checks, so an older release still awaiting a verdict does not
        fail on a check its commit never had. The test suites run with the same requirements."""
        mc = self._minds_chain()
        root = Path(self.tmp.name) / "wt"
        (root / "proofs").mkdir(parents=True)
        calls, fails = [], set()  # (command, directory, extra environment); the commands whose run fails

        def fake(cmd, cwd, env=None):
            calls.append((cmd, cwd, env))
            return cmd[-1] not in fails

        self.assertEqual(mc.witness_checks(root, fake), [])
        self.assertEqual(calls, [])
        suite = root / "experiments" / "witness" / "test_witness.py"
        suite.parent.mkdir(parents=True)
        suite.write_text("")
        self.assertEqual(mc.witness_checks(root, fake), [("experiments/witness", True)])
        self.assertEqual(calls, [([sys.executable, "experiments/witness/test_witness.py"], root,
                                  {"MINDS_REQUIRE_CHAIN": "1", "MINDS_REQUIRE_LEAN": "1"})])
        (root / "proofs" / "Vars1WitnessMain.lean").write_text("")
        calls.clear()
        fails.add("experiments/witness/test_witness.py")
        self.assertEqual(mc.witness_checks(root, fake),
                         [("lake build vars1witness", True), ("experiments/witness", False)])
        self.assertEqual(calls[0][:2], (["lake", "build", "vars1witness"], root / "proofs"))
        # run_checks carries them, and runs every test suite with the requirements; the rules are not rebuilt here
        calls.clear()
        fails.clear()
        with unittest.mock.patch.object(mc, "_run", fake):
            lines, ok = mc.run_checks(root, V.H_LENS_KERNEL)
        self.assertIn("lake build vars1witness OK", lines)
        self.assertIn("experiments/witness OK", lines)
        self.assertFalse(ok)  # no rules module in this tree
        for name in ("test_vars1", "test_vars1_props.py", "experiments/witness/test_witness.py"):
            env = next(e for c, _, e in calls if c[-1] == name)
            self.assertEqual(env, {"MINDS_REQUIRE_CHAIN": "1", "MINDS_REQUIRE_LEAN": "1"}, name)

    def test_101_a_release_is_checked_under_the_requirements_its_commit_pins(self) -> None:
        """verify-release runs today's checks on a release's commit, whose vars1.py refuses a Book I other than the
        one it pins. A release recorded on sigma-glyph 0.8.0 and checked under 1.0.1 would fail on that and be
        recorded INVALID, which no later verdict takes back. So the checks run under this Python where the commit
        pins no requirements or the bytes this checkout pins, and otherwise under one made once from the commit's
        requirements.txt with --require-hashes; one that cannot be made raises before any check runs."""
        mc = self._minds_chain()
        work = Path(self.tmp.name) / "minds"
        work.mkdir()
        g = lambda *a: subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, check=True).stdout.strip()
        g("init", "-q", "-b", "main")
        own = (ROOT_DIR / "requirements.txt").read_bytes()
        old = b"sigma-glyph==0.8.0 \\\n    --hash=sha256:" + b"0" * 64 + b"\n"
        self.assertEqual(mc.interpreter_for(work, None), sys.executable)
        self.assertEqual(mc.interpreter_for(work, own), sys.executable)
        env = work / ".git" / "vars" / "envs" / V.sha256(old).hex()
        calls, made = [], {"ok": False}

        def fake(cmd, cwd, env_=None):
            calls.append((cmd, cwd))
            return made["ok"]

        with unittest.mock.patch.object(mc, "_run", fake):
            with self.assertRaisesRegex(V.VarsError, "cannot install"):
                mc.interpreter_for(work, old)
            self.assertFalse((env / "ready").exists())
            made["ok"] = True
            calls.clear()
            self.assertEqual(mc.interpreter_for(work, old), str(env / "bin" / "python"))
            self.assertEqual(calls, [([sys.executable, "-m", "venv", str(env)], env),
                                     ([str(env / "bin" / "python"), "-m", "pip", "install", "--quiet",
                                       "--require-hashes", "-r", "requirements.txt"], env)])
            self.assertEqual((env / "requirements.txt").read_bytes(), old)
            calls.clear()
            self.assertEqual(mc.interpreter_for(work, old), str(env / "bin" / "python"))
            self.assertEqual(calls, [], "made once per requirements file")

        # checks_at reads the requirements from the release's commit and runs the checks under what they give
        commits = []
        for body in (None, own, old):
            if body is not None:
                (work / "requirements.txt").write_bytes(body)
                g("add", "requirements.txt")
            g("commit", "-q", "--allow-empty", "-m", "c")
            commits.append(g("rev-parse", "HEAD"))
        (work / "requirements.txt").write_bytes(own)  # the checkout itself is not what is read
        asked, seen = [], []

        def pick(repo_dir, requirements):
            asked.append(requirements)
            return f"python-{len(asked)}"

        def spy(root, rules, python=None):
            seen.append(python)
            return ["spy OK"], True

        with unittest.mock.patch.object(mc, "run_checks", spy), unittest.mock.patch.object(mc, "interpreter_for", pick):
            for c in commits:
                self.assertEqual(mc.checks_at(work, c, V.H_LENS_KERNEL), (["spy OK"], True))
        self.assertEqual(asked, [None, own, old])
        self.assertEqual(seen, ["python-1", "python-2", "python-3"])

        def broken(repo_dir, requirements):
            raise V.VarsError("cannot install the commit's requirements.txt")

        seen.clear()
        with unittest.mock.patch.object(mc, "run_checks", spy), unittest.mock.patch.object(mc, "interpreter_for", broken):
            with self.assertRaisesRegex(V.VarsError, "cannot install"):
                mc.checks_at(work, commits[2], V.H_LENS_KERNEL)
        self.assertEqual(seen, [], "no check ran")

        # run_checks runs every test suite under that Python
        root = Path(self.tmp.name) / "wt101"
        (root / "proofs").mkdir(parents=True)
        (root / "experiments" / "witness").mkdir(parents=True)
        (root / "experiments" / "witness" / "test_witness.py").write_text("")
        ran = []
        with unittest.mock.patch.object(mc, "_run", lambda cmd, cwd, env=None: ran.append(cmd) or True):
            mc.run_checks(root, V.H_LENS_KERNEL, python="python-old")
        for name in ("test_vars1", "test_vars1_props.py", "experiments/witness/test_witness.py"):
            self.assertEqual(next(c for c in ran if c[-1] == name)[0], "python-old", name)


    # ---------- who can change a status: §4.2 Pass 3, Grounded, proofs/Vars1/Power.lean ----------

    def _small(self, scope="s", members=("a", "b", "c"), adm=1, acc=1, rules=None):
        return SmallChain(self.repo, scope, members, adm, acc, rules or V.H_LENS_KERNEL_V2)

    def test_102_a_key_withdraws_only_its_own_endorsement(self) -> None:
        """An INVALID verdict withdraws the endorsement of the keys that seal it under its verifier id, and no other
        key's: a verifier id is free text. In the lens, in a client's Pass 3 at the tip and after it."""
        ch = self._small()
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 2, ["a", "b", "c"])
        d = ch.decision("d", at, pol)
        ch.commit(at, [d], [("a", d)])
        at = {}
        va, vb = ch.verdict("va", at, d.id, V.H_ATTESTED, "ana"), ch.verdict("vb", at, d.id, V.H_ATTESTED, "bo")
        ch.commit(at, [va, vb], [("a", va), ("b", vb)])
        self.assertTrue(ch.lens()["settled"][d.id])

        def client() -> bool:
            lens = ch.lens()
            enc = "v2" if lens["rules"] == V.H_LENS_KERNEL_V2 else "v1"
            ki = V.parse_kernel_input(lens["kernel_input"], enc)
            i = next(j for j, kc in enumerate(ki["cells"]) if kc["id"] == d.id)
            got = V.pass3_at_tip(ki, V.kernel_runner(lens["rules"]).run(lens["kernel_input"]), i)[0]
            self.assertEqual(got, lens["settled"][d.id])
            return got

        # c alone names a's verifier id, then b's: neither a's nor b's endorsement moves
        at = {}
        x1 = ch.verdict("x1", at, d.id, V.H_VERDICT_INVALID, "ana")
        ch.commit(at, [x1], [("c", x1)])
        self.assertTrue(client())
        at = {}
        x2 = ch.verdict("x2", at, d.id, V.H_VERDICT_INVALID, "bo")
        ch.commit(at, [x2], [("c", x2)])
        self.assertTrue(client())
        self.assertEqual(ch.lens()["invalidators"][d.id], {PK["c"]})  # the dissent still shows
        # b withdraws its own under its own id: one key left of two
        at = {}
        y = ch.verdict("y", at, d.id, V.H_VERDICT_INVALID, "bo")
        ch.commit(at, [y], [("b", y)])
        self.assertFalse(client())
        self.assertEqual(ch.lens()["endorsers"][d.id], {PK["a"]})
        # under another id its withdrawal does not reach: it attests again and counts
        at = {}
        vb2 = ch.verdict("vb2", at, d.id, V.H_ATTESTED, "bo-2")
        ch.commit(at, [vb2], [("b", vb2)])
        self.assertTrue(client())

        # one verdict sealed by two keys: one withdraws, the other stays counted
        ch2 = self._small("t")
        at = {}
        pol = ch2.policy(at, 1, ["a", "b", "c"])
        e = ch2.decision("e", at, pol)
        ch2.commit(at, [e], [("a", e)])
        at = {}
        w = ch2.verdict("w", at, e.id, V.H_ATTESTED, "both")
        ch2.commit(at, [w], [("a", w), ("b", w)])
        at = {}
        z = ch2.verdict("z", at, e.id, V.H_VERDICT_INVALID, "both")
        ch2.commit(at, [z], [("a", z)])
        lens = ch2.lens()
        self.assertEqual((lens["settled"][e.id], lens["endorsers"][e.id]), (True, {PK["b"]}))

    def test_103_an_invalid_after_the_tip_withdraws_only_its_own_keys(self) -> None:
        """A client holding a projection reads an INVALID recorded after its tip as the lens does: another key's name
        does not reach an endorsement, and its explain says which pair is withdrawn."""
        mc = self._minds_chain()
        ska, skb = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, ska)
        pkb = V.ed25519_pubkey(skb)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, ska, pkb, "bob")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["x OK"])
        mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        _, r2 = mc.release(self.repo_path, ska, "b" * 40, ["x OK"])
        mc.verify_release(self.repo_path, skb, r2["decision"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        d = r1["decision"]
        self.assertTrue(repo.lens("minds")["settled"][d])
        scope = mc.governing_scope(repo)

        def invalid(sk, verifier, name):
            atoms: dict[bytes, bytes] = {}
            w = V.Cell(V.H_SCHEMA["verdict"], self._put_atom(atoms, V.atom_utf8(name)), d,
                       h_attests=self._hv(atoms, [d]),
                       slots=(V.H_EMPTY, V.H_VERDICT_INVALID, self._put_atom(atoms, V.atom_utf8(verifier))))
            tip = repo.ref_commit("minds")
            c = repo.build_candidate_commit("minds", atoms, [w], [V.Seal.sign(sk, w.id, scope)], parent_commit=tip)
            repo.admit_and_advance("minds", c, expected_old=tip)

        verify = lambda: V.verify_attestation(json.loads(json.dumps(V.export_attestation(repo, "minds", d, r2["projection"]))))
        before = verify()
        self.assertEqual((before["attested_at_tip"], before["accepted"]), (True, True))
        invalid(ska, "bob", "minds/names-bob")  # the maintainer's key names bob's verifier id
        self.assertTrue(repo.lens("minds")["settled"][d])
        r = verify()
        self.assertEqual((r["contradicted_after_tip"], r["accepted"]), (False, True))
        self.assertEqual(r["explain"]["after_tip"]["withdrawn"],
                         [{"verifier": "bob", "key": V.ed25519_pubkey(ska).hex()}])
        self.assertEqual(r["explain"]["after_tip"]["withdrawn_endorsers"], [])
        invalid(skb, "bob", "minds/bob-withdraws")  # bob's key, bob's id
        self.assertFalse(repo.lens("minds")["settled"][d])
        r = verify()
        self.assertEqual((r["contradicted_after_tip"], r["accepted"]), (True, False))
        self.assertEqual(r["explain"]["after_tip"]["withdrawn_endorsers"], [pkb.hex()])

    def test_104_grounded_carries_settled_across_relies(self) -> None:
        """§4.2 Grounded: Settled does not cross `relies`, Grounded does; a support in a circle grounds nothing; a
        disjunction through verdicts is expressed; what-if and a client report the loss."""
        ch = self._small()
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 1, ["a", "b"])
        d0 = ch.decision("d0", at, pol)
        ch.commit(at, [d0], [("a", d0)])
        at = {}
        d1 = ch.decision("d1", at, pol, relies=[d0.id])
        v1 = ch.verdict("v1", at, d1.id, V.H_ATTESTED, "ana")
        ch.commit(at, [d1, v1], [("a", d1), ("a", v1)])
        lens = ch.lens()
        # d1 rests on d0, which no one attested: Settled, and not Grounded
        self.assertEqual((lens["settled"][d0.id], lens["settled"][d1.id], lens["stale"][d1.id]), (False, True, False))
        self.assertEqual((lens["grounded"][d0.id], lens["grounded"][d1.id], lens["grounded"][v1.id]), (False, False, True))
        at = {}
        v0 = ch.verdict("v0", at, d0.id, V.H_ATTESTED, "ana")
        ch.commit(at, [v0], [("a", v0)])
        lens = ch.lens()
        self.assertEqual((lens["grounded"][d0.id], lens["grounded"][d1.id]), (True, True))
        # what follows if d0's verifier withdraws: d1 stays Settled and loses Grounded, and what-if says so
        at = {}
        x = ch.verdict("x", at, d0.id, V.H_VERDICT_INVALID, "ana")
        report = ch.repo.what_if(ch.scope, at, [x], [V.Seal.sign(SK["a"], x.id, ch.s.id)])
        row = {r["cell"]: r for r in report["lost"]}
        self.assertEqual(row[d0.id.hex()]["after"], {"settled": False})  # Grounded is told only where Settled does not move
        self.assertEqual(row.get(d1.id.hex(), {}).get("after"), {"grounded": False})
        self.assertEqual(row.get(d1.id.hex(), {}).get("needs", {}).get("ungrounded"), [d0.id.hex()])
        ch.commit(at, [x], [("a", x)])
        lens = ch.lens()
        self.assertEqual((lens["settled"][d1.id], lens["grounded"][d1.id]), (True, False))

        # a verdict's own ground is what it judges: everything on the circle is Settled, nothing Grounded
        at = {}
        c0 = ch.decision("c0", at, pol)
        ch.commit(at, [c0], [("a", c0)])
        at = {}
        w = ch.verdict("w", at, c0.id, V.H_ATTESTED, "ana", relies=[c0.id])
        ch.commit(at, [w], [("a", w)])
        lens = ch.lens()
        self.assertEqual((lens["settled"][c0.id], lens["settled"][w.id]), (True, True))
        self.assertEqual((lens["grounded"][c0.id], lens["grounded"][w.id]), (False, False))
        # a second verdict, founded, grounds them both
        at = {}
        w2 = ch.verdict("w2", at, c0.id, V.H_ATTESTED, "bo")
        ch.commit(at, [w2], [("b", w2)])
        lens = ch.lens()
        self.assertEqual((lens["grounded"][c0.id], lens["grounded"][w.id]), (True, True))

        # the circle is told from a founded chain in a client too, in both bounds
        enc = "v2"
        ki = V.parse_kernel_input(lens["kernel_input"], enc)
        raw = V.kernel_runner(lens["rules"]).run(lens["kernel_input"])
        low, high = V.grounded_at_tip(ki, raw), V.grounded_at_tip(ki, raw, assume_replay=True)
        for i, kc in enumerate(ki["cells"]):
            self.assertEqual((kc["id"].hex(), low[i], high[i]), (kc["id"].hex(), lens["grounded"][kc["id"]], lens["grounded"][kc["id"]]))

    def test_105_any_monotone_circuit_compiles_to_a_chain(self) -> None:
        """A gate is a decision: AND relies on its inputs and carries one verdict; OR, under a policy of one key, carries
        a verdict per input, each relying on that input; a false input is a decision no one attests. On random circuits
        the output's Grounded is the circuit's value, while Settled, which does not cross `relies`, is not."""
        import random
        rng = random.Random(20261105)
        differ = 0
        for trial in range(12):
            ch = self._small(f"c{trial}", members=("a",))
            at: dict[bytes, bytes] = {}
            pol = ch.policy(at, 1, ["a"])
            gates, values = [], []
            for i in range(3):
                g = ch.decision(f"in{i}", at, pol)
                val = rng.random() < 0.6
                cells, signers = [g], [("a", g)]
                if val:
                    v = ch.verdict(f"in{i}.v", at, g.id, V.H_ATTESTED, "a")
                    cells.append(v)
                    signers.append(("a", v))
                ch.commit(at, cells, signers)
                at = {}
                gates.append(g)
                values.append(val)
            for i in range(rng.randint(3, 7)):
                ins = rng.sample(range(len(gates)), 2)
                at = {}
                if rng.random() < 0.5:  # AND
                    g = ch.decision(f"g{i}", at, pol, relies=[gates[j].id for j in ins])
                    v = ch.verdict(f"g{i}.v", at, g.id, V.H_ATTESTED, "a")
                    cells, signers = [g, v], [("a", g), ("a", v)]
                    val = all(values[j] for j in ins)
                else:  # OR
                    g = ch.decision(f"g{i}", at, pol)
                    cells, signers = [g], [("a", g)]
                    for n, j in enumerate(ins):
                        v = ch.verdict(f"g{i}.v{n}", at, g.id, V.H_ATTESTED, f"a{n}", relies=[gates[j].id])
                        cells.append(v)
                        signers.append(("a", v))
                    val = any(values[j] for j in ins)
                ch.commit(at, cells, signers)
                gates.append(g)
                values.append(val)
            lens = ch.lens()
            for g, val in zip(gates, values):
                self.assertEqual(lens["grounded"][g.id], val)
                differ += lens["settled"][g.id] != val
        self.assertGreater(differ, 0, "no circuit told Grounded from Settled")

    def test_106_the_power_table_is_what_a_search_through_the_gate_finds(self) -> None:
        """`GitVarsRepo.power` against a bounded exhaustive search: on small chains, for every coalition of the roster,
        every move a coalition has in one commit, through the real gate. A coalition reaches an effect by a move exactly
        when the table says so (proofs/Vars1/Power.lean). One commit only: where nothing attacks what the status reads,
        a second commit adds nothing a first could not hold, but this test does not show that."""
        names = ("a", "b", "c")
        coalitions = [c for n in range(1, 4) for c in combinations(names, n)]

        def build(tag, adm, thr, tier, members_sign, late=None):
            ch = self._small(tag, adm=adm, acc=1)
            at: dict[bytes, bytes] = {}
            g = ch.axiom("g", at)
            ch.commit(at, [g], [(m, g) for m in names[:adm]])
            at = {}
            pol = ch.policy(at, thr, names)
            d = ch.decision("d", at, pol, relies=[g.id], tier=tier)
            ch.commit(at, [d], [(m, d) for m in names[:adm]])
            ws = {}
            for m in members_sign:
                at = {}
                w = ch.verdict(f"w{m}", at, d.id, V.H_ATTESTED, f"id-{m}")
                ch.commit(at, [w], [(m2, w) for m2 in ((m,) + tuple(x for x in names if x != m)[:adm - 1])])
                ws[m] = w
            if late:  # a seal added later: this key endorses a verdict it cannot evict, and can only withdraw
                ch.commit({}, [], [(late, ws[members_sign[0]])])
            return ch, g, d, ws

        def moves(ch, g, d, ws, co, step):
            """Every move of the coalition `co`, as (cells, atoms, sealing keys)."""
            out = []

            def notice(kind, target):
                at: dict[bytes, bytes] = {}
                if kind == "supersedes":  # a new binding of the target's own name and schema
                    t = target
                    n = V.Cell(t.h_schema, t.h_slot_name, ch.put(at, V.atom_utf8(f"over-{step}")),
                               h_supersedes=ch.put(at, V.atom_hvec([t.id])),
                               h_loss=ch.put(at, V.atom_utf8("superseded")), slots=t.slots)
                    at[t.h_slot_name] = ch.repo_atom(t.h_slot_name)
                    for s_h in t.slots:
                        if ch.has_atom(s_h):
                            at[s_h] = ch.repo_atom(s_h)
                    for fld in (t.h_relies, t.h_attests):
                        if fld != V.H_EMPTY:
                            at[fld] = ch.repo_atom(fld)
                    n = V.Cell(n.h_schema, n.h_slot_name, t.h_payload, h_supersedes=n.h_supersedes, h_loss=n.h_loss,
                               h_relies=t.h_relies, h_attests=t.h_attests, slots=t.slots)
                    return [n], at
                base = ch.axiom(f"notice-{kind}-{step}", at)
                edge = ch.put(at, V.atom_hvec([target.id]))
                if kind == "invalidates":
                    return [V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_invalidates=edge)], at
                return [V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_retires=edge,
                               h_loss=ch.put(at, V.atom_utf8("retired")))], at

            for target in [g, d, *ws.values()]:
                for kind in ("invalidates", "retires", "supersedes"):
                    out.append(notice(kind, target))
            for vid in [f"id-{m}" for m in ws]:  # every coalition may name every verifier id
                at = {}
                x = ch.verdict(f"inv-{vid}-{step}", at, d.id, V.H_VERDICT_INVALID, vid)
                out.append(([x], at))
            at = {}
            all_ids = [ch.verdict(f"inv-all-{m}-{step}", at, d.id, V.H_VERDICT_INVALID, f"id-{m}") for m in ws]
            if all_ids:
                out.append((all_ids, at))
            at = {}
            out.append(([ch.verdict(f"att-{step}", at, d.id, V.H_ATTESTED, f"fresh-{step}")], at))
            return out

        def effects(lens, d) -> Dict[str, bool]:
            return {"live": bool(lens["active"][d.id] and not lens["stale"][d.id]), "settled": bool(lens["settled"][d.id])}

        seen = {"lose_live": 0, "lose_settled": 0, "gain_settled": 0}
        grid = [(1, 2, V.H_PROVISIONAL, "ab", None), (2, 2, V.H_PROVISIONAL, "ab", None), (2, 2, V.H_OWNER, "ab", None),
                (3, 3, V.H_PROVISIONAL, "abc", None), (1, 2, V.H_OWNER, "a", None), (2, 3, V.H_PROVISIONAL, "ab", None),
                (2, 3, V.H_PROVISIONAL, "ab", "c")]
        for n, (adm, thr, tier, signers, late) in enumerate(grid):
            ch, g, d, ws = build(f"p{n}", adm, thr, tier, tuple(signers), late)
            table = ch.repo.power(ch.scope, d.id)
            self.assertTrue(table["exact"])
            start = effects(ch.lens(), d)
            for co in coalitions:
                keyset = sorted(PK[m].hex() for m in co)
                wins = lambda rows: any(set(r) <= set(keyset) for r in rows)
                reached = {"lose_live": False, "lose_settled": False, "gain_settled": False}
                tip0 = ch.tip
                for cells, at in moves(ch, g, d, ws, co, 0):
                    seals = [V.Seal.sign(SK[m], c.id, ch.s.id) for c in cells for m in co]
                    cand = ch.repo.build_candidate_commit(ch.scope, at, cells, seals, parent_commit=tip0)
                    try:
                        ch.repo._check_commit(ch.scope, cand, tip0)
                    except V.VarsError:
                        continue
                    now = effects(ch.repo.lens(ch.scope, at=cand), d)
                    reached["lose_live"] |= start["live"] and not now["live"]
                    reached["lose_settled"] |= start["settled"] and not now["settled"]
                    reached["gain_settled"] |= (not start["settled"]) and start["live"] and now["settled"]
                for eff, hit in reached.items():
                    self.assertEqual((n, co, eff, wins(table[eff])), (n, co, eff, hit))
                    seen[eff] += hit
        for eff, n_hits in seen.items():
            self.assertGreater(n_hits, 0, f"the search never reached {eff}")

    def test_107_what_the_admission_quorum_takes_after_the_wait(self) -> None:
        """`rotation` in the table. One key that alone is the admission quorum rotates the others out under v2 and waits
        the 16 commits. The removed keys have no move left, and a decision whose policy is the admission policy falls to
        it. But a decision with an evaluator policy of its own does not: the rotation gives it no key of that policy."""
        ch = self._small("rot", adm=1, acc=1)
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 2, ["a", "b", "c"])
        own = ch.decision("own", at, pol)
        owner = ch.decision("owner", at, pol, tier=V.H_OWNER)
        ch.commit(at, [own, owner], [("b", own), ("b", owner)])
        table = ch.repo.power(ch.scope, own.id)
        self.assertEqual((table["rotation"]["threshold"], sorted(table["rotation"]["keys"])),
                         (1, sorted(PK[m].hex() for m in ("a", "b", "c"))))
        self.assertIn([PK["b"].hex()], table["lose_live"])  # b, its initial endorser, retires it alone
        at = {}
        keys = ch.put(at, V.atom_hvec([PK["a"]]))
        p1 = ch.put(at, V.atom_pol1(1, keys))
        s1 = V.Cell(V.H_SCHEMA["scope"], ch.s.h_slot_name, ch.s.h_payload, h_supersedes=ch.put(at, V.atom_hvec([ch.s.id])),
                    h_loss=ch.put(at, V.atom_utf8("rotated")), slots=(p1, p1, ch.s.slots[2]))
        ch.commit(at, [s1], [("a", s1)])
        for i in range(16):
            at = {}
            n = ch.axiom(f"tick{i}", at)
            ch.commit(at, [n], [("a", n)])
        self.assertEqual(ch.lens()["scope"], s1.id)
        ch.s = s1
        table = ch.repo.power(ch.scope, own.id)
        self.assertEqual(table["roster"]["admission"]["keys"], [PK["a"].hex()])
        self.assertEqual(table["lose_live"], [])  # out of the rotation's reach
        self.assertEqual(ch.repo.power(ch.scope, owner.id)["lose_live"], [[PK["a"].hex()]])
        # and through the gate: a's notice on `own` does not latch, b's seal is refused, a's notice on `owner` kills it
        at = {}
        base = ch.axiom("notice-own", at)
        notice = V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_invalidates=ch.put(at, V.atom_hvec([own.id])))
        ch.commit(at, [notice], [("a", notice)])
        self.assertTrue(ch.lens()["active"][own.id])
        at = {}
        base = ch.axiom("notice-b", at)
        with self.assertRaises(V.VarsError):
            ch.commit(at, [base], [("b", base)])
        at = {}
        base = ch.axiom("notice-owner", at)
        notice = V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_invalidates=ch.put(at, V.atom_hvec([owner.id])))
        ch.commit(at, [notice], [("a", notice)])
        self.assertFalse(ch.lens()["active"][owner.id])

    def _replayed(self, ch, signer="a"):
        """A contract requiring a computation, Settled by a REPLAYED verdict (`APPLY(I, K)` reduces to `K`)."""
        app = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
        h_app = V.sha256(app)
        env = SR.Environment([h_app], {h_app: app})
        _, cid_hex = SR.root(h_app, env)
        comp = bytes.fromhex(cid_hex)
        at: dict[bytes, bytes] = {h_app: app}
        h_env = ch.put(at, V.atom_environment([h_app]))
        self.assertEqual(ch.put(at, V.atom_computation_root(h_app, h_env)), comp)
        c = V.Cell(V.H_SCHEMA["computation"], ch.put(at, V.atom_utf8(f"{ch.scope}/comp")), comp)
        rel = ch.put(at, V.atom_hvec([c.id]))
        k = V.Cell(V.H_SCHEMA["contract"], ch.put(at, V.atom_utf8(f"{ch.scope}/contract")), ch.put(at, V.atom_utf8("I K is K")),
                   h_relies=rel, slots=(ch.put(at, V.atom_utf8("provisional")), comp, V.H_K, V.H_EMPTY))
        doc, cid, sb = SR.start(cid_hex, h_app)
        res = SR.advance(doc, cid, sb, env, additional_credit=10)
        self.assertEqual(res.outcome, SR.NORMAL_FORM)
        ck = V.Cell(V.H_SCHEMA["checkpoint"], ch.put(at, V.atom_utf8(f"{ch.scope}/ckpt")), ch.put(at, res.state_bytes),
                    h_relies=rel,
                    slots=(comp, ch.put(at, V.atom_u64(10)), ch.put(at, V.atom_u64(res.checkpoint["spent_total"])),
                           ch.put(at, V.atom_u64(res.checkpoint["peak_semantic_size"])), ch.put(at, V.atom_utf8("NORMAL_FORM")),
                           ch.put(at, V.atom_u64(res.checkpoint["transition_claim"]["actions"]))))
        w = V.Cell(V.H_SCHEMA["verdict"], ch.put(at, V.atom_utf8(f"{ch.scope}/replayed")), k.id,
                   h_relies=ch.put(at, V.atom_hvec([ck.id])), h_attests=ch.put(at, V.atom_hvec([k.id])),
                   slots=(ck.id, ch.put(at, V.atom_utf8("REPLAYED")), ch.put(at, V.atom_utf8(SR.VERIFIER_ID))))
        ch.commit(at, [c, k, ck, w], [(signer, x) for x in (c, k, ck, w)])
        return k, ck, w

    def test_108_an_invalid_on_the_checkpoint_withdraws_only_its_own_key(self) -> None:
        """An INVALID verdict that names the checkpoint a witness names, on another cell, withdraws as one on the contract
        does: the key that seals it, under the witness's verifier id, and no other."""
        ch = self._small("rp")
        k, ck, w = self._replayed(ch)
        self.assertTrue(ch.lens()["settled"][k.id])

        def invalid(name, verifier):
            at: dict[bytes, bytes] = {}
            return V.Cell(V.H_SCHEMA["verdict"], ch.put(at, V.atom_utf8(f"{ch.scope}/{name}")), ck.id,
                          h_relies=ch.put(at, V.atom_hvec([ck.id])),
                          slots=(ck.id, V.H_VERDICT_INVALID, ch.put(at, V.atom_utf8(verifier)))), at

        x, at = invalid("other-key", SR.VERIFIER_ID)
        ch.commit(at, [x], [("b", x)])
        self.assertTrue(ch.lens()["settled"][k.id])  # b's verdict does not reach a's endorsement
        y, at = invalid("other-id", "another-verifier")
        ch.commit(at, [y], [("a", y)])
        self.assertTrue(ch.lens()["settled"][k.id])  # a's verdict under another id does not either
        z, at = invalid("own", SR.VERIFIER_ID)
        ch.commit(at, [z], [("a", z)])
        self.assertFalse(ch.lens()["settled"][k.id])

    def test_109_a_client_does_not_accept_what_is_not_grounded(self) -> None:
        """A client recomputes Grounded from a projection's input and output. A decision settled on a ground no one
        attested is not accepted, and it says why; one that rests on a computation it cannot replay gets neither yes nor
        no, and is not accepted."""
        mc = self._minds_chain()
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 1, ["m"])
        d0 = ch.decision("d0", at, pol)
        ch.commit(at, [d0], [("m", d0)])
        at = {}
        d1 = ch.decision("d1", at, pol, relies=[d0.id])
        v1 = ch.verdict("v1", at, d1.id, V.H_ATTESTED, "m")
        ch.commit(at, [d1, v1], [("m", d1), ("m", v1)])
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        bundle = lambda cell, proj: json.loads(json.dumps(V.export_attestation(repo, "minds", cell, proj)))
        r = V.verify_attestation(bundle(d1.id, r1["projection"]))
        self.assertEqual((r["attested_at_tip"], r["grounded_at_tip"], r["accepted"]), (True, False, False))
        self.assertEqual(r["explain"]["grounded"], {"grounded": False, "ungrounded": sorted([d0.id.hex(), d1.id.hex()]),
                                                    "needs_replay": []})
        # d0 attested: both are grounded, and d1 is accepted at a tip that holds the verdict
        at = {}
        v0 = ch.verdict("v0", at, d0.id, V.H_ATTESTED, "m")
        ch.commit(at, [v0], [("m", v0)])
        _, r2 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        r = V.verify_attestation(bundle(d1.id, r2["projection"]))
        self.assertEqual((r["attested_at_tip"], r["grounded_at_tip"], r["accepted"]), (True, True, True))
        self.assertEqual(r["explain"]["grounded"], {"grounded": True, "ungrounded": [], "needs_replay": []})

        # a decision on a contract with a computation: the lens replays it, a client cannot
        k, _, _ = self._replayed(ch, "m")
        at = {}
        d2 = ch.decision("d2", at, pol, relies=[k.id])
        v2 = ch.verdict("v2", at, d2.id, V.H_ATTESTED, "m")
        ch.commit(at, [d2, v2], [("m", d2), ("m", v2)])
        self.assertTrue(repo.lens("minds")["grounded"][d2.id])
        _, r3 = mc.release(self.repo_path, sk, "c" * 40, ["x OK"])
        r = V.verify_attestation(bundle(d2.id, r3["projection"]))
        self.assertEqual((r["attested_at_tip"], r["grounded_at_tip"], r["accepted"]), (True, None, False))
        self.assertEqual(r["explain"]["grounded"]["grounded"], None)
        self.assertIn(k.id.hex(), r["explain"]["grounded"]["needs_replay"])


    # ---------- a client's Grounded, what it names, and what `power` reads ----------

    def _client_agrees(self, ch, computations: bool = False) -> None:
        """A client's two bounds on Grounded hold the lens's answer on every cell, and meet where no computation is read."""
        lens = ch.lens()
        ki = V.parse_kernel_input(lens["kernel_input"], "v2" if lens["rules"] == V.H_LENS_KERNEL_V2 else "v1")
        raw = V.kernel_runner(lens["rules"]).run(lens["kernel_input"])
        low, high = V.grounded_at_tip(ki, raw), V.grounded_at_tip(ki, raw, assume_replay=True)
        for i, kc in enumerate(ki["cells"]):
            g = lens["grounded"][kc["id"]]
            self.assertEqual((kc["id"].hex(), low[i] and not g, g and not high[i]), (kc["id"].hex(), False, False))
            if not computations:
                self.assertEqual((kc["id"].hex(), low[i], high[i]), (kc["id"].hex(), g, g))

    def test_115_a_clients_grounded_is_the_lenss(self) -> None:
        """Beside the counted verdicts: a key's own withdrawal, a question (which has none), a custom schema without its
        quorum (a cell relying on it is Settled and not Grounded), a projection without its witnesses."""
        ch = self._small("cl", adm=2)
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 2, ["a", "b", "c"])
        d = ch.decision("d", at, pol)
        ch.commit(at, [d], [("a", d), ("b", d)])
        at = {}
        va, vb = ch.verdict("va", at, d.id, V.H_ATTESTED, "ana"), ch.verdict("vb", at, d.id, V.H_ATTESTED, "bo")
        ch.commit(at, [va, vb], [("a", va), ("b", va), ("a", vb), ("b", vb)])
        self._client_agrees(ch)
        self.assertTrue(ch.lens()["grounded"][d.id])
        # a withdraws: its endorsement goes through both verdicts under that id, b's stays, one key is under the quorum
        at = {}
        x = ch.verdict("x", at, d.id, V.H_VERDICT_INVALID, "ana")
        ch.commit(at, [x], [("a", x)])
        at = {}
        x2 = ch.verdict("x2", at, d.id, V.H_VERDICT_INVALID, "bo")
        ch.commit(at, [x2], [("a", x2)])
        self.assertFalse(ch.lens()["grounded"][d.id])
        self._client_agrees(ch)

        # a question has no withdrawal: an INVALID verdict under the answer's id takes nothing from it
        at = {}
        p1 = ch.policy(at, 1, ["a"])
        q = V.Cell(V.H_SCHEMA["question"], ch.put(at, V.atom_utf8("cl/q")), ch.put(at, V.atom_utf8("which")),
                   slots=(V.H_SCHEMA["verdict"], p1))
        ch.commit(at, [q], [("a", q), ("b", q)])
        at = {}
        ans = ch.verdict("ans", at, q.id, V.H_ATTESTED, "ana")
        ch.commit(at, [ans], [("a", ans), ("b", ans)])
        at = {}
        y = ch.verdict("y", at, q.id, V.H_VERDICT_INVALID, "ana")
        ch.commit(at, [y], [("a", y), ("b", y)])
        self.assertTrue(ch.lens()["grounded"][q.id])
        self._client_agrees(ch)

        # a custom schema one key of two sealed: not Authorized, so what relies on it is Settled and not Grounded
        at = {}
        sch = V.Cell(V.H_META_SCHEMA, ch.put(at, V.atom_utf8("cl/schema/x")), V.H_EMPTY,
                     slots=(ch.put(at, V.atom_utf8("note:utf8")),))
        ch.commit(at, [sch], [("a", sch)])
        at = {}
        on = ch.axiom("on-schema", at, relies=[sch.id])
        ch.commit(at, [on], [("a", on), ("b", on)])
        lens = ch.lens()
        self.assertEqual((lens["settled"][sch.id], lens["settled"][on.id], lens["grounded"][on.id]), (False, True, False))
        self._client_agrees(ch)

        # a projection its witnesses have not signed
        tip = ch.tip
        h_in, h_st = ch.repo.projection_digests(ch.scope, tip)
        at = {}
        witnesses = ch.put(at, V.atom_pol1(3, ch.put(at, V.atom_hvec(sorted(PK[m] for m in ("a", "b", "c"))))))
        rules = V.chain_rules(ch.scope, ch.repo.chain_deltas(ch.repo.commit_chain(tip)))
        pc = V.Cell(V.H_SCHEMA["projection"], ch.put(at, V.atom_utf8(f"cl/projection/{tip[:12]}")), V.H_EMPTY,
                    slots=(ch.put(at, V.atom_utf8(tip)), rules, h_in, h_st, witnesses))
        ch.commit(at, [pc], [("a", pc), ("b", pc)])
        self.assertFalse(ch.lens()["grounded"][pc.id])
        self._client_agrees(ch)
        ch.commit({}, [], [("c", pc)])
        self.assertTrue(ch.lens()["grounded"][pc.id])
        self._client_agrees(ch)

    def test_116_a_withdrawal_after_the_tip_reaches_grounded(self) -> None:
        """A verdict supplied from after the tip is read for Grounded as for Settled: a decision kept Settled by a verdict
        that rests on an unsettled ground, once the founded verdict's key withdraws, is not accepted."""
        mc = self._minds_chain()
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, sk, PK["a"], "a")
        mc.join(self.repo_path, sk, PK["b"], "b")
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 1, ["m", "a", "b"])
        r0 = ch.decision("r0", at, pol)
        ch.commit(at, [r0], [("m", r0)])
        at = {}
        d = ch.decision("d", at, pol)
        ch.commit(at, [d], [("m", d)])
        at = {}
        founded = ch.verdict("founded", at, d.id, V.H_ATTESTED, "ana")
        unfounded = ch.verdict("unfounded", at, d.id, V.H_ATTESTED, "bo", relies=[r0.id])
        ch.commit(at, [founded, unfounded], [("a", founded), ("b", unfounded)])
        _, rel = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        pc = repo.lens("minds")["cells"][rel["projection"]]
        ch.commit({}, [], [("a", pc), ("b", pc)])
        bundle = lambda: json.loads(json.dumps(V.export_attestation(repo, "minds", d.id, rel["projection"])))
        r = V.verify_attestation(bundle())
        self.assertEqual((r["attested_at_tip"], r["grounded_at_tip"], r["accepted"]), (True, True, True))
        at = {}
        x = ch.verdict("x", at, d.id, V.H_VERDICT_INVALID, "ana")
        ch.commit(at, [x], [("a", x)])
        lens = repo.lens("minds")
        self.assertEqual((lens["settled"][d.id], lens["grounded"][d.id]), (True, False))
        r = V.verify_attestation(bundle())
        self.assertEqual((r["attested_at_tip"], r["grounded_at_tip"], r["contradicted_after_tip"]), (True, True, False))
        self.assertEqual((r.get("grounded_after_tip"), r["accepted"]), (False, False))

    def test_117_what_a_decision_rests_on_is_named(self) -> None:
        """A decision is ungrounded because of what its verdict rests on: a client and what-if name that, and not only
        the decision itself."""
        mc = self._minds_chain()
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 1, ["m"])
        r0 = ch.decision("r0", at, pol)
        ch.commit(at, [r0], [("m", r0)])
        at = {}
        d = ch.decision("d", at, pol)
        ch.commit(at, [d], [("m", d)])
        at = {}
        v = ch.verdict("v", at, d.id, V.H_ATTESTED, "m", relies=[r0.id])
        ch.commit(at, [v], [("m", v)])
        _, rel = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        r = V.verify_attestation(json.loads(json.dumps(V.export_attestation(repo, "minds", d.id, rel["projection"]))))
        names = r["explain"]["grounded"].get("ungrounded", [])
        self.assertEqual((r["grounded_at_tip"], r["accepted"]), (False, False))
        self.assertEqual(sorted(names), sorted(x.id.hex() for x in (d, v, r0)))

        # with a computation under the verdict: the contract is what needs a replay, and the decision is not
        k, _, _ = self._replayed(ch, "m")
        at = {}
        d2 = ch.decision("d2", at, pol)
        ch.commit(at, [d2], [("m", d2)])
        at = {}
        v2 = ch.verdict("v2", at, d2.id, V.H_ATTESTED, "m", relies=[k.id])
        ch.commit(at, [v2], [("m", v2)])
        _, rel = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        r = V.verify_attestation(json.loads(json.dumps(V.export_attestation(repo, "minds", d2.id, rel["projection"]))))
        self.assertEqual((r["grounded_at_tip"], r["explain"]["grounded"]["needs_replay"]), (None, [k.id.hex()]))

        # what-if: d's row loses Grounded through its verdict's ground, and names both
        at = {}
        v0 = ch.verdict("v0", at, r0.id, V.H_ATTESTED, "m")
        ch.commit(at, [v0], [("m", v0)])
        self.assertTrue(repo.lens("minds")["grounded"][d.id])
        at = {}
        x = ch.verdict("x", at, r0.id, V.H_VERDICT_INVALID, "m")
        report = repo.what_if("minds", at, [x], [V.Seal.sign(sk, x.id, ch.s.id)])
        row = {w["cell"]: w for w in report["lost"]}.get(d.id.hex(), {})
        self.assertEqual(row.get("after"), {"grounded": False})
        self.assertEqual(sorted(row.get("needs", {}).get("ungrounded", [])), sorted(c.id.hex() for c in (v, r0)))

    def test_118_power_reads_settled_of_a_decision_and_says_where_it_is_not_exact(self) -> None:
        """The table reads a contract or decision without a computation, and refuses the rest. It reads Settled, so it is
        not exact where the status also turns on other quorums; a seal added to a waiting edge counts."""
        ch = self._small("pw")
        at: dict[bytes, bytes] = {}
        ax = ch.axiom("ax", at)
        pol = ch.policy(at, 1, ["a"])
        q = V.Cell(V.H_SCHEMA["question"], ch.put(at, V.atom_utf8("pw/q")), ch.put(at, V.atom_utf8("which")),
                   slots=(V.H_SCHEMA["verdict"], pol))
        ch.commit(at, [ax, q], [("a", ax), ("a", q)])
        k, ck, w = self._replayed(ch, "a")
        for cell in (ax, q, k, w):
            with self.assertRaisesRegex(V.VarsError, "contract or decision without a computation"):
                ch.repo.power(ch.scope, cell.id)

        # a decision on a decision: Settled is the table's, Grounded turns on another quorum, so it is not exact
        at = {}
        d0 = ch.decision("d0", at, pol)
        d1 = ch.decision("d1", at, pol, relies=[d0.id])
        ch.commit(at, [d0, d1], [("a", d0), ("a", d1)])
        self.assertFalse(ch.repo.power(ch.scope, d1.id)["exact"])
        # the same through a verdict's ground
        at = {}
        d2 = ch.decision("d2", at, pol)
        ch.commit(at, [d2], [("a", d2)])
        at = {}
        v2 = ch.verdict("v2", at, d2.id, V.H_ATTESTED, "a", relies=[d0.id])
        ch.commit(at, [v2], [("a", v2)])
        self.assertFalse(ch.repo.power(ch.scope, d2.id)["exact"])
        # a decision with nothing else under it is exact
        at = {}
        d3 = ch.decision("d3", at, pol)
        ch.commit(at, [d3], [("a", d3)])
        self.assertTrue(ch.repo.power(ch.scope, d3.id)["exact"])

        # an edge waiting for seals: alone b has no quorum, with a's seal already on the notice it has one
        ch2 = self._small("pw2", adm=2)
        at = {}
        pol2 = ch2.policy(at, 2, ["a", "b", "c"])
        d = ch2.decision("d", at, pol2, tier=V.H_OWNER)
        ch2.commit(at, [d], [("a", d), ("b", d)])
        self.assertEqual(sorted(map(len, ch2.repo.power(ch2.scope, d.id)["lose_live"])), [2, 2, 2])
        at = {}
        base = ch2.axiom("waiting", at)
        notice = V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_invalidates=ch2.put(at, V.atom_hvec([d.id])))
        ch2.commit(at, [notice], [("a", notice)])
        self.assertTrue(ch2.lens()["active"][d.id])
        table = ch2.repo.power(ch2.scope, d.id)
        self.assertFalse(table["exact"])  # something already points at it
        self.assertIn([PK["b"].hex()], table["lose_live"])
        ch2.commit({}, [], [("b", notice)])
        self.assertFalse(ch2.lens()["active"][d.id])

    def test_119_what_one_key_can_do_by_an_edge_is_the_admission_thresholds(self) -> None:
        """A rule on the edge into a verdict would close one path of four: with an admission threshold of 1 one key can take
        a verdict, the ground it rests on or that ground by retiring it, and rotate the others out. A threshold of 2 closes
        them all, with no rules change, and a key still admits cells. What it leaves: a quorum can undo a withdrawal."""
        def edge(ch, name, target, keys, kind="invalidates"):
            at: dict[bytes, bytes] = {}
            base = ch.axiom(name, at)
            kw = ({"h_invalidates": ch.put(at, V.atom_hvec([target]))} if kind == "invalidates"
                  else {"h_retires": ch.put(at, V.atom_hvec([target])), "h_loss": ch.put(at, V.atom_utf8("gone"))})
            n = V.Cell(base.h_schema, base.h_slot_name, base.h_payload, **kw)
            ch.commit(at, [n], [(k, n) for k in keys])

        def settled_by_a_and_b(tag, adm):
            """d is 2-of-3, settled by a and b, whose verdicts rest on their own checks, as a release's do."""
            ch = self._small(tag, adm=adm)
            quorum = lambda first: [first, *[k for k in ("a", "b", "c") if k != first][:adm - 1]]
            at: dict[bytes, bytes] = {}
            ca, cb = ch.axiom("check-a", at), ch.axiom("check-b", at)
            ch.commit(at, [ca, cb], [(k, ca) for k in quorum("a")] + [(k, cb) for k in quorum("b")])
            at = {}
            d = ch.decision("d", at, ch.policy(at, 2, ["a", "b", "c"]))
            ch.commit(at, [d], [(k, d) for k in quorum("a")])
            at = {}
            va = ch.verdict("va", at, d.id, V.H_ATTESTED, "ana", relies=[ca.id])
            vb = ch.verdict("vb", at, d.id, V.H_ATTESTED, "bo", relies=[cb.id])
            ch.commit(at, [va, vb], [("a", va), ("b", vb)])
            self.assertTrue(ch.lens()["settled"][d.id])
            return ch, d, va, ca

        paths = (("verdict", "invalidates"), ("check", "invalidates"), ("check", "retires"))
        for i, (what, kind) in enumerate(paths):
            ch, d, va, ca = settled_by_a_and_b(f"one{i}", 1)
            edge(ch, "n", va.id if what == "verdict" else ca.id, ["c"], kind)
            self.assertFalse(ch.lens()["settled"][d.id], (what, kind))
            ch, d, va, ca = settled_by_a_and_b(f"two{i}", 2)
            edge(ch, "n", va.id if what == "verdict" else ca.id, ["c"], kind)
            self.assertTrue(ch.lens()["settled"][d.id], (what, kind))

        # and the table says so: c is in it at 1 and out of it at 2
        ch, d, va, ca = settled_by_a_and_b("t1", 1)
        self.assertIn([PK["c"].hex()], ch.repo.power(ch.scope, d.id)["lose_settled"])
        ch, d, va, ca = settled_by_a_and_b("t2", 2)
        self.assertNotIn([PK["c"].hex()], ch.repo.power(ch.scope, d.id)["lose_settled"])

        # at 1 c rotates the others out and counts the 16 commits itself; at 2 the gate refuses it
        def rotate_out(ch):
            at: dict[bytes, bytes] = {}
            p1 = ch.put(at, V.atom_pol1(1, ch.put(at, V.atom_hvec([PK["c"]]))))
            s1 = V.Cell(V.H_SCHEMA["scope"], ch.s.h_slot_name, ch.s.h_payload, h_supersedes=ch.put(at, V.atom_hvec([ch.s.id])),
                        h_loss=ch.put(at, V.atom_utf8("c alone")), slots=(p1, p1, ch.s.slots[2]))
            ch.commit(at, [s1], [("c", s1)])
            return s1

        ch, *_ = settled_by_a_and_b("r1", 1)
        s1 = rotate_out(ch)
        for i in range(16):
            at = {}
            n = ch.axiom(f"tick{i}", at)
            ch.commit(at, [n], [("c", n)])
        self.assertEqual(ch.lens()["scope"], s1.id)
        ch, *_ = settled_by_a_and_b("r2", 2)
        with self.assertRaisesRegex(V.VarsError, "admission quorum"):
            rotate_out(ch)

        # the tool's way there, on a chain of the live shape: one key raises it, at once, and every flow goes on
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, SK["m"], PK["a"], "a")
        mc.join(self.repo_path, SK["m"], PK["b"], "b")
        self.assertEqual(mc.status(self.repo_path)["admission"], {"threshold": 1, "keys": 3, "one_key_is_the_quorum": True,
                                                                       "keys_on_this_host": 0, "this_host_is_the_quorum": False})
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at = {}
        early = V.Cell(V.H_SCHEMA["decision"], ch.put(at, V.atom_utf8("minds/early")), ch.put(at, V.atom_utf8("no policy of its own")),
                       slots=(ch.put(at, V.atom_utf8("provisional")), V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
        w = ch.verdict("early.v", at, early.id, V.H_ATTESTED, "emm")
        ch.commit(at, [early, w], [("m", early), ("m", w)])
        _, r1 = mc.release(self.repo_path, SK["m"], "a" * 40, ["x OK"])
        before = repo.lens("minds")
        self.assertTrue(before["settled"][early.id])
        with self.assertRaisesRegex(V.VarsError, "a threshold of 4"):
            mc.set_threshold(self.repo_path, SK["m"], 4)
        mc.set_threshold(self.repo_path, SK["m"], 2)
        lens = repo.lens("minds")
        self.assertEqual(mc.status(self.repo_path)["admission"], {"threshold": 2, "keys": 3, "one_key_is_the_quorum": False,
                                                                       "keys_on_this_host": 0, "this_host_is_the_quorum": False})
        self.assertEqual((mc.thresholds(repo), lens["evaluators"][early.id][0]), ((2, 2), 2))
        # a policy of its own does not move; one that falls back to the admission policy does, and a second key mends it
        self.assertFalse(lens["settled"][early.id])
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at = {}
        w2 = ch.verdict("early.w2", at, early.id, V.H_ATTESTED, "ay")
        ch.commit(at, [w2], [("a", w2)])
        self.assertTrue(repo.lens("minds")["settled"][early.id])
        # one key still admits, releases and answers
        ok = lambda *x, **kw: (["x OK"], True)
        _, r2 = mc.release(self.repo_path, SK["m"], "b" * 40, ["x OK"])
        mc.verify_release(self.repo_path, SK["a"], r2["decision"], "a", checks=ok)
        mc.verify_release(self.repo_path, SK["b"], r2["decision"], "b", checks=ok)
        self.assertTrue(repo.lens("minds")["settled"][r2["decision"]])
        # a join now takes the quorum, and keeps the thresholds
        with self.assertRaisesRegex(V.VarsError, "quorum"):
            mc.join(self.repo_path, SK["m"], PK["c"], "c")
        mc.join(self.repo_path, [SK["m"], SK["a"]], PK["c"], "c")
        self.assertEqual((mc.thresholds(repo), len(mc.roster(repo))), ((2, 2), 4))

        # what it leaves: a and b together make c's withdrawn endorsement count again, on a decision of 3 of 3
        ch = self._small("nn", adm=2)
        at = {}
        pol = ch.policy(at, 3, ["a", "b", "c"])
        d = ch.decision("d", at, pol)
        ch.commit(at, [d], [("a", d), ("b", d)])
        at = {}
        ws = [ch.verdict(f"w{m}", at, d.id, V.H_ATTESTED, f"id-{m}") for m in "abc"]
        ch.commit(at, ws, list(zip("abc", ws)))
        at = {}
        x = ch.verdict("x", at, d.id, V.H_VERDICT_INVALID, "id-c")
        ch.commit(at, [x], [("c", x)])
        self.assertFalse(ch.lens()["settled"][d.id])
        edge(ch, "over", x.id, ["a", "b"])
        self.assertTrue(ch.lens()["settled"][d.id])

    # ---------- one history: §4.4 ----------

    def test_110_every_two_tips_of_the_live_chain_read_as_one_history(self) -> None:
        """No honest witness is named: `compare_histories` on every pair of tips of refs/vars/heads/minds, across the
        rotation from v1 to v2 and the joins, whose key indices shift."""
        repo = V.GitVarsRepo(ROOT_DIR)
        if repo.ref_commit("minds") is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            self.skipTest("refs/vars/heads/minds is not fetched in this clone")
        tips = subprocess.run(["git", "-C", str(ROOT_DIR), "rev-list", "--first-parent", "--reverse", "refs/vars/heads/minds"],
                              capture_output=True, text=True, check=True).stdout.split()
        inputs = []
        for t in tips:
            lens = repo.lens("minds", at=t)
            inputs.append(V.parse_kernel_input(lens["kernel_input"], "v2" if lens["rules"] == V.H_LENS_KERNEL_V2 else "v1"))
        self.assertEqual({ki["encoding"] for ki in inputs}, {"v1", "v2"})  # the pairs below cross the encodings
        self.assertGreater(len({ki["commits"] for ki in inputs}), 80)
        for i, a in enumerate(inputs):
            self.assertEqual(V.compare_histories(a, a), ("same", None))
            for b in inputs[i + 1:]:
                self.assertEqual(V.compare_histories(a, b), ("extends", None))
                self.assertEqual(V.compare_histories(b, a), ("behind", None))

    def _fork_at(self, repo, tip):
        """The chain is rewritten to `tip`, and the keys forget what they sealed here: to make the fork the proof is for,
        a key has to get past `refuse_a_fork`, whose own test is 114."""
        subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "refs/vars/heads/minds", tip], check=True)
        marks = subprocess.run(["git", "-C", str(self.repo_path), "for-each-ref", "--format=%(refname)", "refs/vars/witnessed/"],
                               capture_output=True, text=True, check=True).stdout.split()
        for mark in marks:
            subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "-d", mark], check=True)

    def _projection_of(self, repo, scope, tip, key, policy=None, seal_scope=None, named=None):
        """A projection bundle of `tip` that `key` seals, made as a witness would make it, naming the keys of `policy`."""
        deltas = repo.chain_deltas(repo.commit_chain(tip))
        kernel_input, _ = V.kernel_facts(scope, deltas)
        rules = V.chain_rules(scope, deltas)
        output = V.kernel_runner(rules).run(kernel_input)
        at: dict[bytes, bytes] = {}
        put = SmallChain.put
        thr, names = policy or (1, (key,))
        pol = put(at, V.atom_pol1(thr, put(at, V.atom_hvec(sorted(PK[n] for n in names)))))
        cell = V.Cell(V.H_SCHEMA["projection"], put(at, V.atom_utf8(f"{scope}/projection/{tip[:12]}")), V.H_EMPTY,
                      slots=(put(at, V.atom_utf8(named or tip)), rules, V.sha256(kernel_input), V.sha256(output), pol))
        ctx = seal_scope or cell.id
        keys = [key] if isinstance(key, str) else list(key)
        return {"format": V.BUNDLE_FORMAT, "cell": cell.encode().hex(), "atoms": sorted(a.hex() for a in at.values()),
                "seals": [V.Seal.sign(SK[k], cell.id, ctx).encode().hex() for k in keys],
                "input": kernel_input.hex(), "output": output.hex()}

    def _resigned(self, bundle, raw_input, key="m"):
        """The same projection with other input bytes, signed by the key that wants them believed."""
        at: dict[bytes, bytes] = {}
        put = SmallChain.put
        old = V.Cell.decode(bytes.fromhex(bundle["cell"]))
        pol = put(at, V.atom_pol1(1, put(at, V.atom_hvec([PK[key]]))))
        cell = V.Cell(V.H_SCHEMA["projection"], put(at, V.atom_utf8(f"minds/projection/{V.sha256(raw_input).hex()[:12]}")),
                      V.H_EMPTY, slots=(put(at, V.atom_utf8("f" * 40)), old.slots[1], V.sha256(raw_input), old.slots[3], pol))
        return {"format": bundle["format"], "cell": cell.encode().hex(), "atoms": sorted(a.hex() for a in at.values()),
                "seals": [V.Seal.sign(SK[key], cell.id, cell.id).encode().hex()], "input": raw_input.hex(),
                "output": bundle["output"]}

    def _forked_bundles(self, mc):
        """A fork at a release, one key on both sides, three commits on each."""
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r0 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        fork = repo.ref_commit("minds")
        _, r1 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        _, r1b = mc.release(self.repo_path, sk, "c" * 40, ["x OK"])
        side_a = json.loads(json.dumps(V.export_projection(repo, "minds", r1b["projection"])))
        self._fork_at(repo, fork)
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        w = ch.axiom("the-other-side", at)
        ch.commit(at, [w], [("m", w)])
        _, r2 = mc.release(self.repo_path, sk, "d" * 40, ["x OK"])
        _, r2b = mc.release(self.repo_path, sk, "e" * 40, ["x OK"])
        side_b = json.loads(json.dumps(V.export_projection(repo, "minds", r2b["projection"])))
        return side_a, side_b, repo

    def test_120_an_input_that_lies_about_its_history_is_refused(self) -> None:
        """A forker signs its own inputs, so nothing but the reader's parser stands between it and a lie that hides the
        fork. A count below a cell's birth or a seal's commit is what the kernel refuses too. Moving its own cells past the
        other side's count hides nothing: the other side's cells are still missing below it."""
        mc = self._minds_chain()
        side_a, side_b, _ = self._forked_bundles(mc)
        enc = V.verify_projection(side_a)["explain"]["rules"]["encoding"]
        base = 4 if enc == "v2" else 0
        raw = bytes.fromhex(side_a["input"])
        kb = V.parse_kernel_input(bytes.fromhex(side_b["input"]), enc)
        first = V.compare_histories(V.parse_kernel_input(raw, enc), kb)[1]
        self.assertIsInstance(first, int)

        def lying_header(count):
            out = bytearray(raw)
            struct.pack_into("<I", out, base, count)
            return bytes(out)

        for bad in (first, 0):
            with self.assertRaisesRegex(V.VarsError, "beyond its commit count"):
                V.parse_kernel_input(lying_header(bad), enc)
            r = None
            try:
                r = V.compare_projections(self._resigned(side_a, lying_header(bad)), side_b)
            except V.VarsError:
                pass
            self.assertIsNone(r, "a bundle whose input lies about its commit count reads as a history")
        # the last seal of an input, with a commit past the count
        out = bytearray(raw)
        struct.pack_into("<I", out, len(out) - 4, struct.unpack_from("<I", raw, base)[0])
        with self.assertRaisesRegex(V.VarsError, "beyond its commit count"):
            V.parse_kernel_input(bytes(out), enc)

        # every birth and every seal commit moved past the other side's count, the header too: still a fork
        ka = V.parse_kernel_input(raw, enc)
        self.assertEqual(V.compare_histories(ka, kb)[0], "forked")
        shifted = dict(ka, commits=ka["commits"] + 50,
                       cells=[dict(c, birth=c["birth"] + 50 if c["birth"] >= first else c["birth"]) for c in ka["cells"]],
                       seals=[(t, x, k, com + 50 if com >= first else com) for t, x, k, com in ka["seals"]])
        self.assertEqual(V.compare_histories(shifted, kb)[0], "forked")

    def test_121_what_two_witnessed_sides_are_worth(self) -> None:
        """2q - n is reported, not only proved: whether the sides name one policy, and the keys that bound promises. A fork
        no key sealed both of has a code of its own, apart from one history."""
        def side(name, witnesses, policy):
            path = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
            self.addCleanup(shutil.rmtree, path, True)
            for args in (("init", "-q"), ("config", "user.name", "x"), ("config", "user.email", "x@x"), ("config", "gc.auto", "0"), ("config", "maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(path), *args], check=True)
            repo = V.GitVarsRepo(path)
            ch = SmallChain(repo, "s", ("a", "b", "c"), 1, 1, V.H_LENS_KERNEL_V2)
            at: dict[bytes, bytes] = {}
            x = ch.axiom(name, at)
            ch.commit(at, [x], [("a", x)])
            return self._projection_of(repo, "s", ch.tip, witnesses, policy=policy, seal_scope=ch.s.id)

        folder = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, folder, True)
        shutil.copy(ROOT_DIR / "verify" / "minds_verify.py", folder)

        def run(a, b):
            (folder / "a.json").write_text(json.dumps(a))
            (folder / "b.json").write_text(json.dumps(b))
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", "verify-equivocation", "a.json", "b.json"],
                                 cwd=folder, capture_output=True, text=True)
            return out.returncode, json.loads(out.stdout) if out.stdout else None

        three = (2, ("a", "b", "c"))
        code, r = run(side("left", ("a", "b"), three), side("right", ("b", "c"), three))  # 2-of-3 on each side
        self.assertEqual((code, r["equivocation"], r.get("same_witness_policy"), r.get("overlap_bound")), (0, True, True, 1))
        self.assertEqual(r.get("witnessed_both"), [PK["b"].hex()])
        self.assertGreaterEqual(len(r.get("witnessed_both")), r.get("overlap_bound"))  # what `quorum_overlap` proves
        # one of three on each side: no bound, and no key sealed both, a fork that names no one
        one = (1, ("a", "b", "c"))
        code, r = run(side("left", ("a",), one), side("right", ("b",), one))
        self.assertEqual((code, r["relation"], r["equivocation"], r.get("same_witness_policy"), r.get("overlap_bound")),
                         (4, "forked", False, True, 0))
        # two policies: the theorem does not speak
        code, r = run(side("left", ("a", "b"), (2, ("a", "b"))), side("right", ("c",), (1, ("c",))))
        self.assertEqual((code, r["relation"], r.get("same_witness_policy"), r.get("overlap_bound")), (4, "forked", False, None))
        # one history keeps its own code
        a = side("left", ("a",), one)
        self.assertEqual(run(a, a)[0], 1)
        # a side its own policy does not witness promises nothing
        code, r = run(side("left", ("a",), three), side("right", ("a",), three))
        self.assertEqual((code, r["equivocation"], r.get("overlap_bound"), r.get("witnessed_both")),
                         (0, True, None, [PK["a"].hex()]))

    def test_122_two_tips_at_one_count_are_not_one_tip(self) -> None:
        """Two commits at one count are two tips, whatever their inputs say: a fork, here in empty commits. At different
        counts empty commits do read as one history, as §4.4 says. Two outputs of one input are a false output."""
        mc = self._minds_chain()
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        fork = repo.ref_commit("minds")
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        ch.commit({}, [], [])
        tip_a = repo.ref_commit("minds")
        env = dict(os.environ, GIT_COMMITTER_DATE="2001-01-01T00:00:00Z", GIT_AUTHOR_DATE="2001-01-01T00:00:00Z")

        def empty(parent):
            tree = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{parent}^{{tree}}"],
                                  capture_output=True, text=True, check=True).stdout.strip()
            return subprocess.run(["git", "-C", str(self.repo_path), "commit-tree", tree, "-p", parent, "-m", "the other side"],
                                  capture_output=True, text=True, check=True, env=env).stdout.strip()

        tip_b = empty(fork)
        self.assertNotEqual(tip_a, tip_b)
        ctx = mc.governing_scope(repo)
        a = self._projection_of(repo, "minds", tip_a, "m", seal_scope=ctx)
        b = self._projection_of(repo, "minds", tip_b, "m", seal_scope=ctx)
        self.assertEqual(a["input"], b["input"])
        r = V.compare_projections(a, b)
        self.assertEqual((r["relation"], r["equivocation"], r["first_difference"]), ("forked", True, None))
        self.assertEqual(V.compare_projections(a, a)["relation"], "same")
        # at different counts, a fork in empty commits only is not seen: this is what the spec says it does not tell
        c = self._projection_of(repo, "minds", empty(tip_b), "m", seal_scope=ctx)
        self.assertEqual(V.compare_projections(a, c)["relation"], "extends")

        # one tip, one input, two outputs: at least one is false, and the key sealed both
        raw_out = bytearray(bytes.fromhex(a["output"]))
        raw_out[-1] ^= 1
        at: dict[bytes, bytes] = {}
        put = SmallChain.put
        old = V.Cell.decode(bytes.fromhex(a["cell"]))
        pol = put(at, V.atom_pol1(1, put(at, V.atom_hvec([PK["m"]]))))
        liar = V.Cell(V.H_SCHEMA["projection"], put(at, V.atom_utf8("minds/projection/other-output")), V.H_EMPTY,
                      slots=(old.slots[0], old.slots[1], old.slots[2], V.sha256(bytes(raw_out)), pol))
        at[old.slots[0]] = V.atom_utf8(tip_a)
        d = {"format": a["format"], "cell": liar.encode().hex(), "atoms": sorted(x.hex() for x in at.values()),
             "seals": [V.Seal.sign(SK["m"], liar.id, ctx).encode().hex()], "input": a["input"], "output": bytes(raw_out).hex()}
        r = V.compare_projections(a, d)
        self.assertEqual((r["relation"], r["equivocation"], r["sealed_both"]), ("forked", True, [PK["m"].hex()]))

    def test_123_a_spoiled_bundle_is_refused_and_no_crash(self) -> None:
        """Bytes no verifier signed for, and bytes a forker did: every answer is a verdict or a refusal. Exit 3 is an error of
        this file, which no bundle may reach."""
        mc = self._minds_chain()
        side_a, side_b, _ = self._forked_bundles(mc)
        folder = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, folder, True)
        shutil.copy(ROOT_DIR / "verify" / "minds_verify.py", folder)
        (folder / "b.json").write_text(json.dumps(side_b))

        def run(a, cmd="verify-equivocation"):
            (folder / "a.json").write_text(a if isinstance(a, str) else json.dumps(a))
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", cmd, "a.json", "b.json"], cwd=folder,
                                 capture_output=True, text=True)
            return out.returncode, out.stderr

        for shape in ("[]", "3", "null", '"x"'):
            for cmd in ("verify-equivocation", "verify-extends"):
                code, err = run(shape, cmd)
                self.assertEqual((shape, cmd, code), (shape, cmd, 2), err)
            (folder / "a.json").write_text(shape)
            for cmd in ("verify-projection", "verify-attestation", "inspect-projection", "inspect-attestation"):
                out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", cmd, "a.json", "--require", "00" * 32],
                                     cwd=folder, capture_output=True, text=True)
                self.assertEqual((shape, cmd, out.returncode), (shape, cmd, 2), out.stderr)
        code, err = run({"format": V.ATTESTATION_FORMAT, "projection": []})
        self.assertEqual(code, 2, err)

        enc = V.verify_projection(side_a)["explain"]["rules"]["encoding"]
        raw = bytes.fromhex(side_a["input"])
        ki = V.parse_kernel_input(raw, enc)
        n = len(ki["cells"])
        for field, name in ((0, "target"), (1, "context"), (2, "key")):
            out = bytearray(raw)
            struct.pack_into("<I", out, len(out) - 16 + 4 * field, 0xFFFFFF)
            with self.assertRaisesRegex(V.VarsError, f"seal names a {name} outside"):
                V.parse_kernel_input(bytes(out), enc)
            self.assertEqual(run(self._resigned(side_a, bytes(out)))[0], 2)

        # a vector each check alone refuses
        def offsets(data):
            """Where each cell's birth and arity lie, and its first edge's first index if it has one."""
            u = lambda o: struct.unpack_from("<I", data, o)[0]
            base = 4 if enc == "v2" else 0
            off = base + 16
            for _ in range(u(base + 12)):
                off += 40 + 4 * u(off + 36)
            rows = []
            for _ in range(u(base + 4)):
                schema = data[off + 32:off + 64]
                off += 160
                row = {"birth": off + 4, "arity": off + 8, "schema": schema, "slots_end": off + 12 + 32 * u(off + 8), "edge": None}
                off = row["slots_end"] + (8 if enc == "v2" else 0)
                for _ in range(5):
                    if u(off) and row["edge"] is None:
                        row["edge"] = off + 4
                    off += 4 + 4 * u(off)
                if enc == "v2":
                    off += 4 + 8 * u(off)
                rows.append(row)
            return rows

        rows = offsets(raw)
        out = bytearray(raw)
        struct.pack_into("<I", out, rows[-1]["birth"], struct.unpack_from("<I", raw, 4 if enc == "v2" else 0)[0])
        with self.assertRaisesRegex(V.VarsError, "cell born beyond"):
            V.parse_kernel_input(bytes(out), enc)
        out = bytearray(raw)
        struct.pack_into("<I", out, next(row["edge"] for row in rows if row["edge"]), n + 5)
        with self.assertRaisesRegex(V.VarsError, "edge names a cell"):
            V.parse_kernel_input(bytes(out), enc)
        ax = next(row for row in rows if row["schema"] == V.H_SCHEMA["axiom"])
        out = bytearray(raw)
        struct.pack_into("<I", out, ax["arity"], 1)
        out[ax["slots_end"]:ax["slots_end"]] = b"\x11" * 32
        with self.assertRaisesRegex(V.VarsError, "another arity"):
            V.parse_kernel_input(bytes(out), enc)

        # any word of the input changed, under the forker's signature: a verdict or a refusal, never a crash
        import random
        rng = random.Random(20261105)
        codes = set()
        for _ in range(60):
            out = bytearray(raw)
            at = rng.randrange(0, len(out) - 4, 4)
            struct.pack_into("<I", out, at, rng.choice((0, 1, 2, 0xFF, n, n + 1, 0xFFFFFFFF, rng.getrandbits(32))))
            code, err = run(self._resigned(side_a, bytes(out)))
            self.assertIn(code, (0, 1, 2, 4), err)
            codes.add(code)
        self.assertIn(2, codes)

    def test_111_two_bundles_prove_a_fork_and_a_key_that_sealed_both(self) -> None:
        """The two bundles alone, in a fresh folder, with no repository: a fork, the keys that sealed both sides, a
        later tip of one history, a rollback, a chain of another genesis, a tampered input."""
        mc = self._minds_chain()
        sk, pk = SK["m"], PK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        _, r0 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        fork = repo.ref_commit("minds")
        early = V.export_projection(repo, "minds", r0["projection"])
        _, r1 = mc.release(self.repo_path, sk, "b" * 40, ["x OK"])
        _, r1b = mc.release(self.repo_path, sk, "c" * 40, ["x OK"])
        side_a = V.export_projection(repo, "minds", r1b["projection"])
        self._fork_at(repo, fork)
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        other = ch.axiom("other-side", at)
        ch.commit(at, [other], [("m", other)])
        _, r2 = mc.release(self.repo_path, sk, "d" * 40, ["x OK"])
        _, r2b = mc.release(self.repo_path, sk, "e" * 40, ["x OK"])
        side_b = V.export_projection(repo, "minds", r2b["projection"])

        folder = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, folder, True)
        shutil.copy(ROOT_DIR / "verify" / "minds_verify.py", folder)

        def run(cmd, a, b):
            (folder / "a.json").write_text(json.dumps(a))
            (folder / "b.json").write_text(json.dumps(b))
            out = subprocess.run([sys.executable, "-I", "-S", "minds_verify.py", cmd, "a.json", "b.json"], cwd=folder,
                                 capture_output=True, text=True)
            return out.returncode, (json.loads(out.stdout) if out.stdout else None), out.stderr

        for a, b in ((side_a, side_b), (side_b, side_a)):
            code, r, _ = run("verify-equivocation", a, b)
            self.assertEqual((code, r["relation"], r["equivocation"], r["sealed_both"]), (0, "forked", True, [pk.hex()]))
            self.assertEqual(r["chain"], mc.governing_scope(repo).hex())
            self.assertIsInstance(r["first_difference"], int)
            self.assertEqual(run("verify-extends", a, b)[0], 1)
        # one history: no accusation, and a rollback told from an extension
        code, r, _ = run("verify-equivocation", early, side_a)
        self.assertEqual((code, r["relation"], r["equivocation"], r["sealed_both"]), (1, "extends", False, []))
        self.assertEqual(run("verify-extends", early, side_a)[0], 0)
        code, r, _ = run("verify-extends", side_a, early)
        self.assertEqual((code, r["relation"]), (1, "behind"))
        self.assertEqual(run("verify-extends", side_a, side_a)[:2][0], 0)
        # an attestation bundle carries the same evidence, and one without a projection says nothing of a history
        att = json.loads(json.dumps(V.export_attestation(repo, "minds", r2["decision"], r2b["projection"])))
        self.assertEqual(run("verify-equivocation", att, side_a)[1]["relation"], "forked")
        code, _, err = run("verify-equivocation", {k: v for k, v in att.items() if k != "projection"}, side_a)
        self.assertEqual(code, 2)
        self.assertIn("without a projection", err)
        # bytes that do not hash to what the key sealed prove nothing
        tampered = dict(side_a, input=side_a["input"][:-2] + ("00" if side_a["input"][-2:] != "00" else "01"))
        code, _, err = run("verify-equivocation", tampered, side_b)
        self.assertEqual(code, 2)
        self.assertIn("does not hash", err)
        code, _, err = run("verify-equivocation", {k: v for k, v in side_a.items() if k not in ("input", "output")}, side_b)
        self.assertEqual(code, 2)
        self.assertIn("without its input", err)

        # one scope and one roster are one chain to this check, begun twice or not: a key on both is named
        other = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, other, True)
        for args in (("init", "-q"), ("config", "user.name", "x"), ("config", "user.email", "x@x"), ("config", "gc.auto", "0"), ("config", "maintenance.auto", "false")):
            subprocess.run(["git", "-C", str(other), *args], check=True)
        mc.init(other, sk)
        again = V.GitVarsRepo(other)
        self.assertEqual(mc.governing_scope(again), mc.governing_scope(repo))
        mc.release(other, sk, "2" * 40, ["x OK"])
        _, r9 = mc.release(other, sk, "3" * 40, ["x OK"])
        code, r, _ = run("verify-equivocation", side_a, V.export_projection(again, "minds", r9["projection"]))
        self.assertEqual((code, r["relation"], r["sealed_both"]), (0, "forked", [pk.hex()]))

        # a chain of another genesis, under the same key: another scope, so two chains and no fork
        with unittest.mock.patch.object(mc, "SCOPE", "another"):
            mc.init(self.repo_path, sk)
            _, r3 = mc.release(self.repo_path, sk, "f" * 40, ["x OK"])
            _, r3b = mc.release(self.repo_path, sk, "1" * 40, ["x OK"])
            another = V.export_projection(repo, "another", r3b["projection"])
        code, r, _ = run("verify-equivocation", side_a, another)
        self.assertEqual((code, r["relation"], r["equivocation"], r["sealed_both"], r["chain"]),
                         (1, "unrelated", False, [], None))

    def test_112_a_fork_without_a_shared_key_names_no_one(self) -> None:
        """A fork whose sides no key sealed both is a fork and no equivocation; and a fork shows in what the facts name:
        a cell's birth, a seal, a key behind a seal."""
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, SK["m"], PK["a"], "a")
        fork = repo.ref_commit("minds")
        _, r1 = mc.release(self.repo_path, SK["m"], "a" * 40, ["x OK"])
        _, r1b = mc.release(self.repo_path, SK["m"], "b" * 40, ["x OK"])
        side_m = V.export_projection(repo, "minds", r1b["projection"])
        self._fork_at(repo, fork)
        repo = V.GitVarsRepo(self.repo_path)
        _, r2 = mc.release(self.repo_path, SK["a"], "c" * 40, ["x OK"])
        _, r2b = mc.release(self.repo_path, SK["a"], "d" * 40, ["x OK"])
        side_a = V.export_projection(repo, "minds", r2b["projection"])
        r = V.compare_projections(json.loads(json.dumps(side_m)), json.loads(json.dumps(side_a)))
        self.assertEqual((r["relation"], r["equivocation"], r["sealed_both"]), ("forked", False, []))

        def parsed(ch):
            lens = ch.lens()
            return V.parse_kernel_input(lens["kernel_input"], "v2")

        def chain(tag, moves):
            """Two sides of one genesis in two repositories: `moves` runs on a chain after a common commit."""
            path = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
            self.addCleanup(shutil.rmtree, path, True)
            for args in (("init", "-q"), ("config", "user.name", "x"), ("config", "user.email", "x@x"), ("config", "gc.auto", "0"), ("config", "maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(path), *args], check=True)
            ch = SmallChain(V.GitVarsRepo(path), "s", ("a", "b", "c"), 1, 1, V.H_LENS_KERNEL_V2)
            at: dict[bytes, bytes] = {}
            base = ch.axiom("base", at)
            ch.commit(at, [base], [("a", base)])
            moves(ch, base)
            return ch

        def cell(ch, name, key):
            at: dict[bytes, bytes] = {}
            x = ch.axiom(name, at)
            ch.commit(at, [x], [(key, x)])

        # the same cells, born in another order
        p = parsed(chain("x", lambda ch, b: (cell(ch, "x", "a"), cell(ch, "y", "a"))))
        q = parsed(chain("y", lambda ch, b: (cell(ch, "y", "a"), cell(ch, "x", "a"))))
        self.assertEqual(V.compare_histories(p, q), ("forked", 2))
        # the same cells at the same births, one key behind a cell on one side and another on the other
        p = parsed(chain("k", lambda ch, b: cell(ch, "x", "a")))
        q = parsed(chain("l", lambda ch, b: cell(ch, "x", "b")))
        self.assertEqual(V.compare_histories(p, q), ("forked", 2))
        # the same cells and seal keys, a seal in another commit
        p = parsed(chain("s", lambda ch, b: (ch.commit({}, [], [("b", b)]), cell(ch, "x", "a"))))
        q = parsed(chain("t", lambda ch, b: (cell(ch, "x", "a"), ch.commit({}, [], [("b", b)]))))
        self.assertEqual(V.compare_histories(p, q)[0], "forked")
        # a shorter side that the longer one extends only in its later commits: one history
        p = parsed(chain("u", lambda ch, b: cell(ch, "x", "a")))
        q = parsed(chain("v", lambda ch, b: (cell(ch, "x", "a"), cell(ch, "y", "b"))))
        self.assertEqual(V.compare_histories(p, q), ("extends", None))

        # a policy atom only the shorter side holds, in a commit with no cell: it is not a prefix of the other
        def orphan(ch, b):
            at: dict[bytes, bytes] = {}
            ch.policy(at, 1, ["a"])
            ch.commit(at, [], [])
        def blank(ch, b):
            ch.commit({}, [], [])
            cell(ch, "y", "a")
        p = parsed(chain("o", orphan))
        q = parsed(chain("w", blank))
        self.assertEqual(V.compare_histories(p, q)[0], "forked")

        # a key joins whose bytes sort before the others': every key index shifts, and it is still one history
        path = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, path, True)
        for args in (("init", "-q"), ("config", "user.name", "x"), ("config", "user.email", "x@x"), ("config", "gc.auto", "0"), ("config", "maintenance.auto", "false")):
            subprocess.run(["git", "-C", str(path), *args], check=True)
        low, *high = sorted(("a", "b", "c"), key=lambda n: PK[n])
        ch = SmallChain(V.GitVarsRepo(path), "j", tuple(high), 1, 1, V.H_LENS_KERNEL_V2)
        cell(ch, "before", high[0])
        before = parsed(ch)
        at = {}
        keys = ch.put(at, V.atom_hvec(sorted(PK[n] for n in (low, *high))))
        pol = ch.put(at, V.atom_pol1(1, keys))
        s1 = V.Cell(V.H_SCHEMA["scope"], ch.s.h_slot_name, ch.s.h_payload, h_supersedes=ch.put(at, V.atom_hvec([ch.s.id])),
                    h_loss=ch.put(at, V.atom_utf8("a key joins")), slots=(pol, pol, ch.s.slots[2]))
        ch.commit(at, [s1], [(high[0], s1)])
        ch.s = s1
        cell(ch, "after", low)
        after = parsed(ch)
        self.assertNotEqual(sorted({k for _, _, k, c in before["seals"]}),
                            sorted({k for _, _, k, c in after["seals"] if c < before["commits"]}))  # they did shift
        self.assertEqual(V.compare_histories(before, after), ("extends", None))
        self.assertEqual(V.compare_histories(after, before), ("behind", None))

    def test_113_one_input_for_one_tip_byte_for_byte(self) -> None:
        """Two projections at one count whose inputs differ in no fact compared are still not one tip: one tip has one
        input. Here the sides differ only in a policy atom no cell names."""
        mc = self._minds_chain()
        sk = SK["m"]
        mc.init(self.repo_path, sk)
        repo = V.GitVarsRepo(self.repo_path)
        fork = repo.ref_commit("minds")
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        ch.commit({}, [], [])
        _, r1 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        side_a = V.export_projection(repo, "minds", r1["projection"])
        self._fork_at(repo, fork)
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        ch.policy(at, 1, ["a"])
        ch.commit(at, [], [])
        _, r2 = mc.release(self.repo_path, sk, "a" * 40, ["x OK"])
        side_b = V.export_projection(repo, "minds", r2["projection"])
        r = V.compare_projections(json.loads(json.dumps(side_a)), json.loads(json.dumps(side_b)))
        self.assertEqual(V.parse_kernel_input(bytes.fromhex(side_a["input"]), "v1")["commits"],
                         V.parse_kernel_input(bytes.fromhex(side_b["input"]), "v1")["commits"])
        self.assertEqual((r["relation"], r["equivocation"], r["sealed_both"]), ("forked", True, [PK["m"].hex()]))
        # and a key that names one tip for both sides: only the bytes tell them apart
        named = V.compare_projections(side_a, side_a)["a"]["tip"]
        same_name = self._projection_of(repo, "minds", V.compare_projections(side_b, side_b)["a"]["tip"], "m",
                                        seal_scope=mc.governing_scope(repo), named=named)
        r = V.compare_projections(side_a, same_name)
        self.assertEqual((r["a"]["tip"], r["b"]["tip"]), (named, named))
        self.assertEqual((r["relation"], r["first_difference"], r["equivocation"]), ("forked", None, True))

    def test_114_a_clone_seals_no_projection_on_a_fork_of_what_it_sealed(self) -> None:
        """Every path that seals a projection, in one clone: it remembers the newest tip those projections name, and refuses
        a chain that does not descend from it. A verdict lost in a push race is no fork. A clone that never fetched that
        memory is not protected; test 125 is the witness that keeps it in the repository."""
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, SK["m"], PK["b"], "bob")
        ok = lambda *a, **kw: (["x OK"], True)
        remembered = lambda: mc.witnessed_tip(self.repo_path, PK["b"])
        forget = lambda pk: subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "-d", mc.witnessed_ref(pk)], check=True)
        rewrite = lambda tip: subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "refs/vars/heads/minds", tip],
                                             check=True)

        _, r1 = mc.release(self.repo_path, SK["m"], "a" * 40, ["x OK"])
        named_by_r1 = V.parse_utf8(repo.lens("minds")["atoms"][repo.lens("minds")["cells"][r1["projection"]].slots[0]])
        parent = repo.ref_commit("minds")
        c1, good, _ = mc.verify_release(self.repo_path, SK["b"], r1["decision"], "bob", checks=ok)
        self.assertEqual((good, remembered()), (True, named_by_r1))  # what it sealed names this tip, not its own commit

        # Bob's commit loses a push race: the published chain moves on from the same parent without it. No fork of
        # anything Bob sealed, so he answers again
        rewrite(parent)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        other = ch.axiom("someone-else-pushed-first", at)
        ch.commit(at, [other], [("m", other)])
        again, good, _ = mc.verify_release(self.repo_path, SK["b"], r1["decision"], "bob", checks=ok)
        self.assertTrue(good)

        # extending goes on, and the memory follows the newest tip sealed
        _, r2 = mc.release(self.repo_path, SK["m"], "b" * 40, ["x OK"])
        named_by_r2 = V.parse_utf8(repo.lens("minds")["atoms"][repo.lens("minds")["cells"][r2["projection"]].slots[0]])
        fork = repo.ref_commit("minds")
        mc.verify_release(self.repo_path, SK["b"], r2["decision"], "bob", checks=ok)
        self.assertEqual(remembered(), named_by_r2)

        # the chain is rewritten below what it sealed: refused, and no ref moves
        below = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{named_by_r2}^"], capture_output=True,
                               text=True, check=True).stdout.strip()
        rewrite(below)
        forget(PK["m"])  # whoever rewrites has no memory of it: its own guard has its turn below
        _, r3 = mc.release(self.repo_path, SK["m"], "c" * 40, ["x OK"])
        tip = repo.ref_commit("minds")
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.verify_release(self.repo_path, SK["b"], r3["decision"], "bob", checks=ok)
        self.assertEqual(repo.ref_commit("minds"), tip)

        # a rotation names no projection, and a key that remembers a history still seals none on a fork of it
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.set_threshold(self.repo_path, SK["b"], 2)
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.join(self.repo_path, SK["b"], PK["c"], "c")
        self.assertEqual(repo.ref_commit("minds"), tip)

        # `release` seals a projection as well: one path, one guard
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.release(self.repo_path, SK["b"], "d" * 40, ["x OK"])
        self.assertEqual(repo.ref_commit("minds"), tip)
        # the key `release` sealed for remembers too, and refuses on a fork of that
        self.assertIsNotNone(mc.witnessed_tip(self.repo_path, PK["m"]))
        rewrite(below)
        forget(PK["m"])
        mc.release(self.repo_path, SK["m"], "e" * 40, ["x OK"])
        sealed = mc.witnessed_tip(self.repo_path, PK["m"]) or tip
        rewrite(subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{sealed}^"], capture_output=True, text=True,
                               check=True).stdout.strip())
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.release(self.repo_path, SK["m"], "f" * 40, ["x OK"])

        # no memory, no protection: this is what a clone that never fetched it has
        forget(PK["m"])
        forget(PK["b"])
        mc.release(self.repo_path, SK["m"], "1" * 40, ["x OK"])

    def test_125_a_witness_with_no_disk_refuses_a_rewritten_chain(self) -> None:
        """A witness that starts each run on an empty disk, as the GitHub Actions witness does: it fetches the chain and its
        memory, answers, and pushes both. When the chain is rewritten under it, the next fresh run refuses, even with
        nothing to answer, and moves nothing. Who can rewrite the memory ref too defeats this."""
        origin = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
        self.addCleanup(shutil.rmtree, origin, True)
        subprocess.run(["git", "init", "-q", "--bare", str(origin)], check=True)
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, SK["m"], PK["b"], "bot")
        git = lambda path, *args: subprocess.run(["git", "-C", str(path), *args], capture_output=True, text=True, check=True).stdout.strip()
        publish = lambda: git(self.repo_path, "push", "-q", "--force", str(origin), "refs/vars/heads/minds")
        ok = lambda *a, **kw: (["x OK"], True)
        ref = mc.witnessed_ref(PK["b"])

        def fresh_clone():
            """An empty runner after the workflow's forced fetch."""
            d = Path(tempfile.mkdtemp(dir=self.repo_path.parent))
            self.addCleanup(shutil.rmtree, d, True)
            subprocess.run(["git", "init", "-q", str(d)], check=True)
            for args in (("config", "user.name", "x"), ("config", "user.email", "x@x"), ("config", "gc.auto", "0"), ("config", "maintenance.auto", "false")):
                git(d, *args)
            git(d, "fetch", "-q", "--no-tags", str(origin), "+refs/vars/*:refs/vars/*")
            return d

        def fresh_run():
            """One run of the workflow: the fetch, the witness, the push."""
            d = fresh_clone()
            done = mc.witness(d, SK["b"], "bot", checks=ok)
            pushing = ["refs/vars/heads/minds"]
            if mc.witnessed_tip(d, PK["b"]):
                pushing.append(ref)
            git(d, "push", "-q", "--atomic", str(origin), *pushing)
            return done

        _, r1 = mc.release(self.repo_path, SK["m"], "a" * 40, ["x OK"])
        publish()
        answered = fresh_run()
        self.assertEqual([x["verdict"] for x in answered], ["ATTESTED"])
        settled_r1_tip = git(origin, "rev-parse", "refs/vars/heads/minds")
        git(self.repo_path, "fetch", "-q", str(origin), "+refs/vars/heads/minds:refs/vars/heads/minds")
        repo = V.GitVarsRepo(self.repo_path)
        ch = SmallChain.attach(repo, "minds", mc.governing_scope(repo))
        at: dict[bytes, bytes] = {}
        between = ch.axiom("a-commit-with-nothing-waiting-below-it", at)
        ch.commit(at, [between], [("m", between)])
        _, r2 = mc.release(self.repo_path, SK["m"], "b" * 40, ["x OK"])
        publish()
        fresh_run()
        remembered = git(origin, "rev-parse", ref)
        tip_after_r2 = git(origin, "rev-parse", "refs/vars/heads/minds")
        self.assertIn(remembered, V.GitVarsRepo(origin).commit_chain(tip_after_r2))
        before_rewrite = remembered
        # nothing new to answer, on the honest chain: a run is quiet
        self.assertEqual(fresh_run(), [])

        # the chain is rewritten on the remote below what the key sealed, and nothing is waiting for it
        below = settled_r1_tip
        git(origin, "update-ref", "refs/vars/heads/minds", below)
        tip = git(origin, "rev-parse", "refs/vars/heads/minds")
        self.assertEqual(mc.awaiting(fresh_clone(), PK["b"]), [])
        d = fresh_clone()
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.witness(d, SK["b"], "bot", checks=ok)
        self.assertEqual(git(origin, "rev-parse", "refs/vars/heads/minds"), tip)
        self.assertEqual(git(origin, "rev-parse", ref), before_rewrite)

        # a key that has answered before starts with its memory, from what the chain shows it sealed
        git(origin, "update-ref", "refs/vars/heads/minds", tip_after_r2)
        git(origin, "update-ref", "-d", ref)
        fresh_run()
        read_ref = lambda: subprocess.run(["git", "-C", str(origin), "rev-parse", "--verify", "--quiet", ref],
                                          capture_output=True, text=True).stdout.strip()
        derived = read_ref()
        self.assertEqual(derived, before_rewrite)
        self.assertIn(derived, V.GitVarsRepo(origin).commit_chain(tip_after_r2))
        # and the memory only moves on: at a further tip whose seals name no more, it stays where it was
        git(self.repo_path, "fetch", "-q", str(origin), "+refs/vars/heads/minds:refs/vars/heads/minds")
        at2: dict[bytes, bytes] = {}
        further = ch.axiom("a-further-commit-beyond-sealed-tip", at2)
        ch.commit(at2, [further], [("m", further)])
        publish()
        further_tip = git(origin, "rev-parse", "refs/vars/heads/minds")
        git(origin, "update-ref", ref, further_tip)
        d = fresh_clone()
        self.assertEqual(mc.witness(d, SK["b"], "bot", checks=ok), [])
        self.assertEqual(mc.witnessed_tip(d, PK["b"]), further_tip)

        # who can rewrite the memory with the chain defeats this: named in the spec, and shown here
        git(origin, "update-ref", "refs/vars/heads/minds", below)
        git(origin, "update-ref", ref, below)
        fresh_run()  # it answers on the rewritten chain, with no complaint

        # the workflow does what this test does, and forces nothing but the fetch
        flow = (ROOT_DIR / ".github" / "workflows" / "witness.yml").read_text()
        self.assertIn('for ref in "$memory" "$ledger"; do', flow)
        self.assertIn('git push --atomic origin "${refs[@]}"', flow)
        self.assertEqual(flow.count("--force"), 0)

    def test_126_a_rules_change_at_a_threshold_of_two_takes_two_seals(self) -> None:
        """Raising the threshold must not make a rules change impossible. Through the real gate: on a threshold of 2 one seal is
        refused and two pass, by the function and by the command line, and a key that remembers a history seals no change on
        a fork of it. `join` and `threshold` read the same `--key`."""
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, SK["m"], PK["a"], "a")
        _, r1 = mc.release(self.repo_path, SK["m"], "a" * 40, ["x OK"])
        kw = {"input": self._fuzz_counterexample(), "budget": self.BUDGET, "refusal": 7}
        rules = V.H_LENS_KERNEL_V1B
        files = {}
        for name in ("m", "a"):
            files[name] = self.repo_path / f"{name}.seed"
            files[name].write_text(SK[name].hex())
        def run(*argv):
            """The command's exit code, or what refused it: a refusal here fails on the assertion and not as a crash."""
            try:
                return mc._main([*argv])
            except V.VarsError as e:
                return str(e)

        with unittest.mock.patch.object(mc, "ROOT", self.repo_path):
            self.assertEqual(run("threshold", "2", "--key", str(files["m"])), 0)
        self.assertEqual(mc.thresholds(repo), (2, 2))

        # one seal is refused, by the gate's quorum; nothing moves
        tip = repo.ref_commit("minds")
        with self.assertRaisesRegex(V.VarsError, "admission quorum"):
            mc.change_rules(self.repo_path, SK["m"], "hardening", rules, mc.shadow(self.repo_path, rules), **kw)
        self.assertEqual(repo.ref_commit("minds"), tip)

        # a key that remembers a history seals no change on a fork of it
        _, r2 = mc.release(self.repo_path, SK["a"], "b" * 40, ["x OK"])
        self.assertEqual(mc.witnessed_tip(self.repo_path, PK["a"]), tip)
        top = repo.ref_commit("minds")
        below = subprocess.run(["git", "-C", str(self.repo_path), "rev-parse", f"{tip}^"], capture_output=True, text=True,
                               check=True).stdout.strip()
        subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "refs/vars/heads/minds", below], check=True)
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.change_rules(self.repo_path, [SK["a"]], "hardening", rules, mc.shadow(self.repo_path, rules), **kw)
        subprocess.run(["git", "-C", str(self.repo_path), "update-ref", "refs/vars/heads/minds", top], check=True)

        # two seals pass, by the command line, and the change governs
        manifest = self.repo_path / "manifest.json"
        manifest.write_text(json.dumps(mc.shadow(self.repo_path, rules)))
        inp = self.repo_path / "input.bin"
        inp.write_bytes(kw["input"])
        argv = ["change-rules", "hardening", rules.hex(), "--manifest", str(manifest), "--input", str(inp),
                "--budget", str(kw["budget"]), "--refusal", str(kw["refusal"])]
        with unittest.mock.patch.object(mc, "ROOT", self.repo_path):
            self.assertIn("admission quorum", run(*argv, "--key", str(files["m"])))
            self.assertEqual(run(*argv, "--key", str(files["m"]), "--key", str(files["a"])), 0)
        self.assertEqual(mc.governing_rules(repo), rules)
        self.assertEqual(mc.thresholds(repo), (2, 2))
        self.assertEqual(mc.replay_changes(self.repo_path)[0][1], "REPLAYED")
        # and a join by the command line, which needs both too
        with unittest.mock.patch.object(mc, "ROOT", self.repo_path):
            self.assertIn("admission quorum", run("join", PK["c"].hex(), "c", "--key", str(files["m"])))
            self.assertEqual(run("join", PK["c"].hex(), "c", "--key", str(files["m"]), "--key", str(files["a"])), 0)
        self.assertEqual(mc.thresholds(repo), (2, 2))

        # the condition for the first outside key is where whoever runs `join` reads it
        self.assertIn("Before the first key of someone outside joins", mc.join.__doc__)
        self.assertIn("Run it before the first key of someone outside joins", (ROOT_DIR / "README.md").read_text())


    # ---------- two scopes: §4.4 Between two scopes, proofs/Vars1/Morphism.lean ----------

    def _two_scopes(self, adm_there=2):
        """A scope `alpha` that imports from a scope `beta`, in one repository."""
        here = SmallChain(self.repo, "alpha", ("a", "b"), 1, 1, V.H_LENS_KERNEL_V2)
        there = SmallChain(self.repo, "beta", ("p", "q", "c"), adm_there, 1, V.H_LENS_KERNEL_V2)
        return here, there

    def _import(self, here, there, cells, accept=None, cross=()):
        """A commit of `here` carrying `cells` of `there` with their own seals and its scope, acceptances of `accept` (all of them
        by default), and `here`'s cross-seals on `cross`. Returns the acceptances."""
        atoms_there, _, seals_there = self.repo.read_cas_tree(there.tip)
        _, cells_here, _ = self.repo.read_cas_tree(here.tip)
        at = dict(atoms_there)
        new = [c for c in cells if c.id not in cells_here]
        if there.s.id not in cells_here:
            new = [there.s, *new]
        seals = [x for x in seals_there.values() if x.h_target in {c.id for c in new}]
        accs = []
        for c in (cells if accept is None else accept):
            acc = V.Cell(V.H_SCHEMA["acceptance"], here.put(at, V.atom_utf8(f"alpha/accept.{c.id.hex()[:12]}.{len(cells_here)}")), c.id,
                         slots=(here.put(at, V.atom_utf8("beta")), there.s.id))
            accs.append(acc)
        seals += [V.Seal.sign(SK["a"], x.id, here.s.id) for x in accs]
        seals += [V.Seal.sign(SK["a"], x.id, here.s.id) for x in cross]
        tip = here.tip
        c = self.repo.build_candidate_commit("alpha", at, [*new, *accs], seals, parent_commit=tip)
        self.repo.admit_and_advance("alpha", c, expected_old=tip)
        return accs

    def _notice(self, ch, name, targets, keys, kind="invalidates"):
        at: dict[bytes, bytes] = {}
        base = ch.axiom(name, at)
        vec = ch.put(at, V.atom_hvec(sorted(targets)))
        n = V.Cell(base.h_schema, base.h_slot_name, base.h_payload, **(
            {"h_invalidates": vec} if kind == "invalidates" else {"h_retires": vec, "h_loss": ch.put(at, V.atom_utf8("gone"))}))
        ch.commit(at, [n], [(k, n) for k in keys])
        return n

    def test_127_an_import_does_not_read_as_its_source(self) -> None:
        """A cross-seal is on a cell, and only `A`'s keys count in `A`. So `A` can latch an edge `B` has not; a cell whose edges `B`
        latched only in part has no seal of `A` that reads it as `B` does; and an edge into a decision of `B`'s keys is out of `A`'s
        reach. A decision that falls back to the admission policy reads `A`'s policy, not `B`'s."""
        standing = lambda L, c: bool(L["active"][c.id] and not L["stale"][c.id])

        # an edge B has not authorized: A's cross-seal latches it, and x is dead here and alive there
        here, there = self._two_scopes()
        at: dict[bytes, bytes] = {}
        x = there.axiom("x", at)
        there.commit(at, [x], [("p", x), ("q", x)])
        self._import(here, there, [x])
        w = self._notice(there, "w", [x.id], ["c"])
        self.assertTrue(standing(there.lens(), x))
        self._import(here, there, [w], cross=[w])
        self.assertFalse(standing(here.lens(), x))

        # and the exact condition met: an edge B latched by its quorum, into a cell of no policy of its own, and A's cross-seal
        # latches it too. Here every status agrees, which is what `import_faithful` says of such a set
        at = {}
        y = there.axiom("y", at)
        there.commit(at, [y], [("p", y), ("q", y)])
        self._import(here, there, [y])
        wy = self._notice(there, "wy", [y.id], ["p", "q"])
        self._import(here, there, [wy], cross=[wy])
        L, M = here.lens(), there.lens()
        for c in (y, wy):
            for bit in ("invalidated", "retired", "superseded", "active", "stale"):
                self.assertEqual((c.id.hex(), bit, bool(L[bit][c.id])), (c.id.hex(), bit, bool(M[bit][c.id])))

        # two edges of one source, one latched in B: neither choice of A reads both
        for cross in (False, True):
            tag = "y" if cross else "n"
            here2 = SmallChain(self.repo, f"al{tag}", ("a", "b"), 1, 1, V.H_LENS_KERNEL_V2)
            there2 = SmallChain(self.repo, f"be{tag}", ("p", "q", "c"), 2, 1, V.H_LENS_KERNEL_V2)
            at = {}
            x1, x2 = there2.axiom("x1", at), there2.axiom("x2", at)
            there2.commit(at, [x1, x2], [("p", x1), ("q", x1), ("q", x2), ("c", x2)])
            w = self._notice(there2, "w", [x1.id, x2.id], ["p"], kind="retires")  # p endorsed x1 at birth, and not x2
            L = there2.lens()
            self.assertEqual((standing(L, x1), standing(L, x2)), (False, True))
            atoms_there, _, seals_there = self.repo.read_cas_tree(there2.tip)
            at = dict(atoms_there)
            ids = [c.id for c in (x1, x2, w)]
            accs = [V.Cell(V.H_SCHEMA["acceptance"], here2.put(at, V.atom_utf8(f"al{tag}/accept.{i}")), c,
                           slots=(here2.put(at, V.atom_utf8(f"be{tag}")), there2.s.id)) for i, c in enumerate(ids)]
            seals = [v for v in seals_there.values() if v.h_target in {*ids, there2.s.id}]
            seals += [V.Seal.sign(SK["a"], a.id, here2.s.id) for a in accs]
            if cross:
                seals.append(V.Seal.sign(SK["a"], w.id, here2.s.id))
            tip = here2.tip
            c = self.repo.build_candidate_commit(f"al{tag}", at, [there2.s, x1, x2, w, *accs], seals, parent_commit=tip)
            self.repo.admit_and_advance(f"al{tag}", c, expected_old=tip)
            L = here2.lens()
            self.assertEqual((standing(L, x1), standing(L, x2)), (False, False) if cross else (True, True))

        # an edge into a decision whose evaluator policy names only B's keys: A's cross-seal does not reach it
        at = {}
        pol = there.policy(at, 2, ["p", "q", "c"])
        d = there.decision("d", at, pol)
        there.commit(at, [d], [("p", d), ("q", d)])
        self._import(here, there, [d])
        kill = self._notice(there, "kill", [d.id], ["p", "q"])
        self.assertFalse(standing(there.lens(), d))
        self._import(here, there, [kill], cross=[kill])
        self.assertTrue(standing(here.lens(), d))

        # Settled: a verdict's seals count under the scope A pinned, for a policy of its own; a fallback reads A's admission
        at = {}
        fall = there.decision("fall", at, V.H_EMPTY)
        there.commit(at, [fall], [("p", fall), ("q", fall)])
        at = {}
        v_d = there.verdict("v-d", at, d.id, V.H_ATTESTED, "pe")
        v_f = there.verdict("v-f", at, fall.id, V.H_ATTESTED, "pe")
        there.commit(at, [v_d, v_f], [("p", v_d), ("q", v_d), ("p", v_f), ("q", v_f)])
        self._import(here, there, [fall, v_d, v_f])
        L, M = here.lens(), there.lens()
        self.assertEqual((M["settled"][fall.id], L["settled"][fall.id]), (True, False))

    def test_128_what_a_scope_can_do_instead(self) -> None:
        """With no cross-seal, per cell, a scope follows whether a cell stands by its own acceptance alone, whoever's keys hold it:
        a cell `B` keeps stands while pinned, and one `B` lost falls when `A` drops the pin, and comes back on a new one. A withdrawal
        comes across as it is. What cannot be followed: a rebinding of a decision of `B`'s keys, whose supersedes edge `A` cannot latch."""
        here, there = self._two_scopes()
        standing = lambda L, c: bool(L["active"][c.id] and not L["stale"][c.id])
        at: dict[bytes, bytes] = {}
        pol = there.policy(at, 2, ["p", "q", "c"])
        x1, x2 = there.axiom("x1", at), there.axiom("x2", at)
        d = there.decision("d", at, pol)
        there.commit(at, [x1, x2, d], [("p", x1), ("q", x1), ("q", x2), ("c", x2), ("p", d), ("q", d)])
        accs = dict(zip(("x1", "x2", "d"), self._import(here, there, [x1, x2, d])))

        # B loses x1 to a notice sealed by its initial endorser, and d to its quorum. Nothing of it needs A's seal on it
        self._notice(there, "w", [x1.id, x2.id], ["p"], kind="retires")
        self._notice(there, "kill", [d.id], ["p", "q"])
        M = there.lens()
        self.assertEqual((standing(M, x1), standing(M, x2), standing(M, d)), (False, True, False))
        L = here.lens()
        self.assertEqual((standing(L, x1), standing(L, x2), standing(L, d)), (True, True, True))
        self._notice(here, "drop-x1", [accs["x1"].id], ["a"])
        self._notice(here, "drop-d", [accs["d"].id], ["a"])
        L = here.lens()
        self.assertEqual((standing(L, x1), standing(L, x2), standing(L, d)), (False, True, False))

        # what rests on it here falls with it, and it comes back on a new acceptance
        at = {}
        mine = here.axiom("mine", at, relies=[x1.id])
        here.commit(at, [mine], [("a", mine)])
        self.assertTrue(here.lens()["stale"][mine.id] or not here.lens()["active"][mine.id])
        self._import(here, there, [], accept=[x1])
        L = here.lens()
        self.assertEqual((standing(L, x1), standing(L, mine)), (True, True))

        # a withdrawal comes across without A's seal: Settled of a policy of its own follows
        at = {}
        p1 = there.policy(at, 2, ["p", "q", "c"])
        e = there.decision("e", at, p1)
        there.commit(at, [e], [("p", e), ("q", e)])
        at = {}
        va, vb = there.verdict("va", at, e.id, V.H_ATTESTED, "pe"), there.verdict("vb", at, e.id, V.H_ATTESTED, "qu")
        there.commit(at, [va, vb], [("p", va), ("q", vb), ("q", va), ("p", vb)])
        self._import(here, there, [e, va, vb])
        self.assertEqual((there.lens()["settled"][e.id], here.lens()["settled"][e.id]), (True, True))
        at = {}
        no = there.verdict("no", at, e.id, V.H_VERDICT_INVALID, "pe")
        there.commit(at, [no], [("p", no), ("q", no)])
        at = {}
        no2 = there.verdict("no2", at, e.id, V.H_VERDICT_INVALID, "qu")
        there.commit(at, [no2], [("p", no2), ("q", no2)])
        self._import(here, there, [no, no2])
        self.assertEqual((there.lens()["settled"][e.id], here.lens()["settled"][e.id]), (False, False))

        # a rebinding: B's new binding of a decision of its keys stands in B. In A its supersedes edge can never latch
        at = {}
        p2 = there.policy(at, 2, ["p", "q", "c"])
        old = there.decision("rebound", at, p2)
        there.commit(at, [old], [("p", old), ("q", old)])
        self._import(here, there, [old])
        at = {}
        new = V.Cell(old.h_schema, old.h_slot_name, there.put(at, V.atom_utf8("rebound again")), h_supersedes=there.put(at, V.atom_hvec([old.id])),
                     h_loss=there.put(at, V.atom_utf8("rebound")), slots=old.slots)
        at.update({h: there.repo_atom(h) for h in old.slots if there.has_atom(h)})
        at[old.h_slot_name] = there.repo_atom(old.h_slot_name)
        there.commit(at, [new], [("p", new), ("q", new)])
        self.assertEqual((standing(there.lens(), new), standing(there.lens(), old)), (True, False))
        self._import(here, there, [new], cross=[new])
        L = here.lens()
        self.assertEqual((standing(L, new), standing(L, old)), (False, True))

    def test_129_lag_reads_what_two_scopes_disagree_on(self) -> None:
        """`lag`: which imported cells stand on one side and not the other, why, what `A` can do about it, and what here rests on them.
        It reads, and moves no ref."""
        here, there = self._two_scopes()
        at: dict[bytes, bytes] = {}
        pol = there.policy(at, 2, ["p", "q", "c"])
        x, y, z = there.axiom("x", at), there.axiom("y", at), there.axiom("z", at)
        d = there.decision("d", at, pol)
        there.commit(at, [x, y, z, d], [("p", c) for c in (x, y, z, d)] + [("q", c) for c in (x, y, z, d)])
        accs = dict(zip("xyzd", self._import(here, there, [x, y, z, d])))
        at = {}
        mine = here.axiom("mine", at, relies=[x.id])
        ours = here.decision("ours", at, V.H_EMPTY, relies=[mine.id])
        here.commit(at, [mine, ours], [("a", mine), ("a", ours)])
        lag = lambda: V.lag(self.repo, "alpha", self.repo, "beta")
        r = lag()
        self.assertEqual((r["shared"], r["lag"]), (4, []))  # the four cells; a scope cell is no claim of either side

        # B loses x by a notice A has not imported: dead there, alive here, and A can drop the pin; what rests here is named
        wx = self._notice(there, "wx", [x.id], ["p", "q"])
        tips = (here.tip, there.tip)
        row = {w["cell"]: w for w in lag()["lag"]}
        self.assertEqual(sorted(row), [x.id.hex()])
        rx = row[x.id.hex()]
        self.assertEqual((rx["stands_here"], rx["stands_there"], rx["follow"]), (True, False, "drop-acceptance"))
        self.assertEqual(rx["edges_there_only"], [{"source": wx.id.hex(), "kind": "invalidates", "source_here": False}])
        self.assertEqual(rx["pinned_by"], [accs["x"].id.hex()])
        self.assertEqual(rx["rests_here"], sorted(c.id.hex() for c in (mine, ours)))
        self.assertEqual((here.tip, there.tip), tips)

        # A follows by dropping the pin: in step again on whether it stands, and the edge A has not latched still shows
        self._notice(here, "drop-x", [accs["x"].id], ["a"])
        row = {w["cell"]: w for w in lag()["lag"]}
        self.assertEqual((row[x.id.hex()]["stands_here"], row[x.id.hex()]["stands_there"], row[x.id.hex()]["follow"]), (False, False, None))

        # an edge A latched and B did not: dead here, alive there, and only undoing the source would bring it back
        wy = self._notice(there, "wy", [y.id], ["c"])
        self._import(here, there, [wy], cross=[wy])
        ry = {w["cell"]: w for w in lag()["lag"]}[y.id.hex()]
        self.assertEqual((ry["stands_here"], ry["stands_there"], ry["follow"]), (False, True, "invalidate-source-here"))
        self.assertEqual(ry["edges_here_only"], [{"source": wy.id.hex(), "kind": "invalidates", "source_here": True}])

        # a cell A dropped and B keeps: accept it again
        self._notice(here, "drop-z", [accs["z"].id], ["a"])
        rz = {w["cell"]: w for w in lag()["lag"]}[z.id.hex()]
        self.assertEqual((rz["stands_here"], rz["stands_there"], rz["follow"]), (False, True, "accept"))

        # a rebinding of a cell of no policy of its own: its supersedes edge waits for A, and A's seal brings the two sides together
        at = {}
        u = there.axiom("u", at)
        there.commit(at, [u], [("p", u), ("q", u)])
        self._import(here, there, [u])
        at = {h: there.repo_atom(h) for h in u.slots if there.has_atom(h)}
        at[u.h_slot_name] = there.repo_atom(u.h_slot_name)
        nu = V.Cell(u.h_schema, u.h_slot_name, there.put(at, V.atom_utf8("u again")), h_supersedes=there.put(at, V.atom_hvec([u.id])),
                    h_loss=there.put(at, V.atom_utf8("rebound")), slots=u.slots)
        there.commit(at, [nu], [("p", nu), ("q", nu)])
        self._import(here, there, [nu])
        rn = {w["cell"]: w for w in lag()["lag"]}.get(nu.id.hex(), {})
        self.assertEqual((rn.get("stands_here"), rn.get("stands_there"), rn.get("follow")), (False, True, "cross-seal"))
        self._import(here, there, [nu], accept=[], cross=[nu])
        self.assertEqual(sorted({w["cell"] for w in lag()["lag"]} & {u.id.hex(), nu.id.hex()}), [])

        # a rebinding of a decision of B's keys: out of A's reach
        at = {}
        new = V.Cell(d.h_schema, d.h_slot_name, there.put(at, V.atom_utf8("d again")), h_supersedes=there.put(at, V.atom_hvec([d.id])),
                     h_loss=there.put(at, V.atom_utf8("rebound")), slots=d.slots)
        at.update({h: there.repo_atom(h) for h in d.slots if there.has_atom(h)})
        at[d.h_slot_name] = there.repo_atom(d.h_slot_name)
        there.commit(at, [new], [("p", new), ("q", new)])
        self._import(here, there, [new], cross=[new])
        rows = {w["cell"]: w for w in lag()["lag"]}
        self.assertEqual((rows[new.id.hex()]["stands_here"], rows[new.id.hex()]["stands_there"], rows[new.id.hex()]["follow"]),
                         (False, True, "out-of-reach"))

    def test_130_a_release_settles_on_a_majority_and_a_pin_keeps_a_veto(self) -> None:
        """With three members a release and its projection need two: one member who does not answer holds nothing back
        (antigravity held thirteen releases back under unanimity). A reader who pins the silent member's key still
        refuses until it answers, and it may answer a settled release."""
        mc = self._minds_chain()
        self.assertEqual([mc.majority(n) for n in range(1, 7)], [1, 2, 2, 3, 3, 4])
        ska, skb, skc = b"\x07" * 32, b"\x08" * 32, b"\x09" * 32
        pka, pkb, pkc = (V.ed25519_pubkey(k) for k in (ska, skb, skc))
        mc.init(self.repo_path, ska)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, ska, pkb, "bob")
        mc.join(self.repo_path, ska, pkc, "carol")
        ok = lambda *a, **kw: (["test_vars1 OK"], True)
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])
        lens = repo.lens("minds")
        self.assertFalse(lens["settled"][r1["decision"]], "the maintainer alone does not settle a release of three")
        thr, evaluators = lens["evaluators"][r1["decision"]]
        self.assertEqual((thr, set(evaluators)), (2, {pka, pkb, pkc}))
        self.assertEqual((mc.awaiting(self.repo_path, pkb), mc.awaiting(self.repo_path, pkc)),
                         ([r1["decision"]], [r1["decision"]]))

        mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=ok)
        _, r2 = mc.release(self.repo_path, ska, "b" * 40, ["test_vars1 OK"])
        mc.verify_release(self.repo_path, skb, r2["decision"], "bob", checks=ok)
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][r1["decision"]], "two of three settle it; carol never answered")
        self.assertTrue(lens["settled"][r2["projection"]], "two of three witness the projection that covers r1")
        self.assertEqual(mc.awaiting(self.repo_path, pkc), [], "a settled release waits for no one")
        row = {r["id"]: r for r in mc.status(self.repo_path)["releases"]}[r1["decision"].hex()]
        self.assertEqual((row["settled"], row["threshold"], row["attested_by"], row["awaiting"]),
                         (True, 2, sorted([pka.hex(), pkb.hex()]), []))

        self.assertEqual(mc.covering_projection(repo, r1["decision"]), r2["projection"])
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertTrue(V.verify_attestation(b, require=[pka, pkb])["accepted"])
        pinned = V.verify_attestation(b, require=[pka, pkc])
        self.assertFalse(pinned["accepted"], "a reader who pins carol keeps her veto")
        self.assertEqual(pinned["required_missing"], [pkc.hex()])

        # carol answers the settled release; a projection whose tip holds her verdict, and that she witnesses, then
        # satisfies the pin (acceptance is about the projection's tip, §4.4)
        mc.verify_release(self.repo_path, skc, r1["decision"], "carol", checks=ok)
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r2["projection"])))
        self.assertEqual(V.verify_attestation(b, require=[pka, pkc])["required_missing"], [pkc.hex()],
                         "her verdict came after r2's projection's tip")
        _, r3 = mc.release(self.repo_path, ska, "c" * 40, ["test_vars1 OK"])
        mc.verify_release(self.repo_path, skc, r3["decision"], "carol", checks=ok)
        b = json.loads(json.dumps(V.export_attestation(repo, "minds", r1["decision"], r3["projection"])))
        self.assertTrue(V.verify_attestation(b, require=[pka, pkc])["accepted"])
        self.assertEqual(V.verify_attestation(b, require=[pka, pkb, pkc])["required_missing"], [pkb.hex()],
                         "every pinned key witnesses the projection: bob has not witnessed r3's")

    def test_131b_attest_and_bundle_take_a_cell_as_why_names_it(self) -> None:
        """`attest` and `bundle` take a cell as `why` reads one: its full id, its slot name, 8 or more hex digits of its
        id or 7 or more of the released commit, and each gives the same bundle; a name no cell answers is refused in
        words (a stranger named release bbfa5abd88b0 by its commit and was refused, 2026-11-22)."""
        mc = self._minds_chain()
        ska = b"\x07" * 32
        mc.init(self.repo_path, ska)
        _, r1 = mc.release(self.repo_path, ska, "ab" * 20, ["test_vars1 OK"])
        _, r2 = mc.release(self.repo_path, ska, "cd" * 20, ["test_vars1 OK"])
        did, pid = r1["decision"].hex(), r2["projection"].hex()

        def run(*argv):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                try:
                    code = mc._main(list(argv))
                except (V.VarsError, ValueError) as e:     # an id it cannot read: a refusal, not a crash
                    return ("refused", str(e))
            return code, out.getvalue()
        held = mc.ROOT
        mc.ROOT = self.repo_path
        try:
            forms = [did, f"minds/release/{'ab' * 6}", did[:10], "ab" * 4]
            attests = [run("attest", f) for f in forms]
            bundles = [run("bundle", f) for f in (pid, pid[:12])]
            nothing = run("attest", "minds/release/nothing")
        finally:
            mc.ROOT = held
        self.assertTrue(all(a == attests[0] for a in attests) and attests[0][0] == 0, [a[:1] for a in attests])
        self.assertIsInstance(json.loads(attests[0][1]), dict, "an attestation bundle")
        self.assertTrue(bundles[0] == bundles[1] and bundles[0][0] == 0, [b[:1] for b in bundles])
        self.assertEqual(nothing[0], "refused", nothing)

    def test_131d_tensions_reads_one_tip(self) -> None:
        """tensions() builds its goals and its report from one read of the chain's tip: a writer advancing the ref
        between the two reads must not leave the newer tip named with its release missing (codex finding c149b4d9)."""
        mc = self._minds_chain()
        sk = bytes([7]) * 32
        mc.init(self.repo_path, sk)
        old, _ = mc.release(self.repo_path, sk, '11' * 20, ['test_vars1 OK'])
        new, _ = mc.release(self.repo_path, sk, '22' * 20, ['test_vars1 OK'])

        def set_tip(t):
            subprocess.run(['git', '-C', str(self.repo_path), 'update-ref', 'refs/vars/heads/minds', t], check=True)
        expected = {t: {r['target_goal'] for r in mc.tensions(self.repo_path, tip=t)['tensions']} for t in (old, new)}
        self.assertNotEqual(expected[old], expected[new])
        set_tip(old)
        dp = mc._load_decisions_profile()
        original, reads = dp.FR.Tip, []

        def advance_after_read(*args, **kwargs):
            snap = original(*args, **kwargs)
            reads.append(snap.tip)
            if len(reads) == 1:
                set_tip(new)
            return snap
        with unittest.mock.patch.object(dp.FR, 'Tip', side_effect=advance_after_read):
            got = mc.tensions(self.repo_path)
        self.assertEqual({r['target_goal'] for r in got['tensions']}, expected[got['tip']])
        self.assertEqual(got['tip'], reads[0])

    def test_131c_tensions_runs_profile_over_chain_tip(self) -> None:
        """`minds_chain.py tensions` (obligation 3b23e070): runs `experiments/decisions/profile.py` over the chain's
        tip in one call — default profile over all evaluated cells, explicit `--profile`, `--min-cut`, `--since`,
        JSON and text views — surfacing FRAGILITY, INCOMPLETENESS and UNREALIZED_POSSIBILITY."""
        mc = self._minds_chain()
        ska, skb, skc, skd, ske = b"\x07" * 32, b"\x08" * 32, b"\x09" * 32, b"\x0a" * 32, b"\x0b" * 32
        mc.init(self.repo_path, ska)
        _, r1 = mc.release(self.repo_path, ska, "11" * 20, ["test_vars1 OK"])
        for sk, name in ((skb, "bob"), (skc, "carol"), (skd, "dave"), (ske, "eve")):
            mc.join(self.repo_path, [ska], V.ed25519_pubkey(sk), name)
        # 5-key roster -> release majority is 3; ska's verdict leaves deficit=2 (INCOMPLETENESS)
        r2_tip, r2 = mc.release(self.repo_path, ska, "22" * 20, ["test_vars1 OK"])
        # r1 is Grounded with 1 key (fragile at min-cut 2); r2 needs 2 more keys (INCOMPLETENESS)
        def run(*argv):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                try:
                    code = mc._main(list(argv))
                except (V.VarsError, ValueError) as e:
                    return ("refused", str(e))
            return code, out.getvalue()

        held = mc.ROOT
        mc.ROOT = self.repo_path
        try:
            rc_j, out_j = run("tensions", "--json", "--min-cut", "2")
            rc_t, out_t = run("tensions", "--min-cut", "2")
            doc_j = json.loads(out_j)
            # Bob attests r2 -> deficit drops from 2 to 1 -> UNREALIZED_POSSIBILITY with --since
            v_bob = V.Cell(V.H_SCHEMA["verdict"], V.sha256(V.atom_utf8("minds/verdict/bob-r2")),
                           r2["decision"], h_attests=V.sha256(V.atom_hvec([r2["decision"]])),
                           slots=(V.H_EMPTY, V.H_ATTESTED, V.sha256(V.atom_utf8("bob"))))
            atoms = {V.sha256(a): a for a in (V.atom_utf8("minds/verdict/bob-r2"),
                                               V.atom_hvec([r2["decision"]]), V.atom_utf8("bob"))}
            s_id = mc.NextTip(self.repo_path).scope
            cand = self.repo.build_candidate_commit(mc.SCOPE, atoms, [v_bob],
                                                    [V.Seal.sign(skb, v_bob.id, s_id)], parent_commit=r2_tip)
            self.repo.admit_and_advance(mc.SCOPE, cand, expected_old=r2_tip)
            rc_s, out_s = run("tensions", "--json", "--since", r2_tip)
            doc_s = json.loads(out_s)
            # Explicit --profile JSON targeting only r1 with min_cut_threshold=1 has no fragility
            pf = self.repo_path / "prof.json"
            pf.write_text(json.dumps({
                "format": "minds.decisions.profile@1",
                "goals": [r1["decision"].hex()],
                "preferences": {"min_cut_threshold": 1},
            }))
            rc_p, out_p = run("tensions", "--profile", str(pf), "--json")
            doc_p = json.loads(out_p)
            # r1 was released before bob..eve joined (1-of-1 policy); a 3rd release on the 5-key roster with min-cut 1
            # and --min-voices 4 once settled by 3 keys surfaces MONOCULTURE without FRAGILITY
            r3_tip, r3 = mc.release(self.repo_path, ska, "33" * 20, ["test_vars1 OK"])
            s3 = mc.NextTip(self.repo_path).scope
            v_b3 = V.Cell(V.H_SCHEMA["verdict"], V.sha256(V.atom_utf8("minds/verdict/bob-r3")),
                          r3["decision"], h_attests=V.sha256(V.atom_hvec([r3["decision"]])),
                          slots=(V.H_EMPTY, V.H_ATTESTED, V.sha256(V.atom_utf8("bob"))))
            v_c3 = V.Cell(V.H_SCHEMA["verdict"], V.sha256(V.atom_utf8("minds/verdict/carol-r3")),
                          r3["decision"], h_attests=V.sha256(V.atom_hvec([r3["decision"]])),
                          slots=(V.H_EMPTY, V.H_ATTESTED, V.sha256(V.atom_utf8("carol"))))
            a3 = {V.sha256(a): a for a in (V.atom_utf8("minds/verdict/bob-r3"), V.atom_utf8("minds/verdict/carol-r3"),
                                           V.atom_hvec([r3["decision"]]), V.atom_utf8("bob"), V.atom_utf8("carol"))}
            c3 = self.repo.build_candidate_commit(mc.SCOPE, a3, [v_b3, v_c3],
                                                  [V.Seal.sign(skb, v_b3.id, s3), V.Seal.sign(skc, v_c3.id, s3)],
                                                  parent_commit=r3_tip)
            self.repo.admit_and_advance(mc.SCOPE, c3, expected_old=r3_tip)
            rc_m, out_m = run("tensions", "--min-cut", "1", "--min-voices", "4", "--json")
            rc_mt, out_mt = run("tensions", "--min-cut", "1", "--min-voices", "4")
            doc_m = json.loads(out_m)
            bad = run("tensions", "--min-cut", "not-an-int")
            bad_v = run("tensions", "--min-voices", "not-an-int")
        finally:
            mc.ROOT = held
        kinds_j = {t["kind"] for t in doc_j["tensions"]}
        self.assertEqual(rc_j, 0)
        self.assertIn("FRAGILITY", kinds_j)
        self.assertIn("INCOMPLETENESS", kinds_j)
        self.assertTrue(any(t.get("slot_name") == f"minds/release/{'11' * 6}" for t in doc_j["tensions"]))
        self.assertEqual(rc_t, 0)
        self.assertIn("FRAGILITY", out_t)
        self.assertEqual(rc_s, 0)
        self.assertIn("UNREALIZED_POSSIBILITY", {t["kind"] for t in doc_s["tensions"]})
        self.assertEqual(rc_p, 0)
        self.assertEqual(doc_p["tensions"], [])
        self.assertEqual((rc_m, rc_mt), (0, 0))
        mono_goals = [t["target_goal"] for t in doc_m["tensions"] if t["kind"] == "MONOCULTURE"]
        self.assertEqual(mono_goals, [r3["decision"].hex()])
        self.assertIn("MONOCULTURE 1", out_mt)
        self.assertEqual(bad[0], "refused", bad)
        self.assertEqual(bad_v[0], "refused", bad_v)

    def test_131_why_names_whom_a_cell_waits_for_and_the_first_cell_that_does_not_hold(self) -> None:
        """`minds_chain.py why`: a release that waits names the member it waits for, and once that member answers,
        whose keys count, by the verifier ids their verdicts give; a release whose check is invalidated is not live,
        and the path goes down to the check and names the edge into it; a decision that is Settled but rests on a
        Provisional release is not Grounded, and the path goes down to that release and whom it waits for."""
        mc = self._minds_chain()
        ska, skb = b"\x07" * 32, b"\x08" * 32
        pka, pkb = V.ed25519_pubkey(ska), V.ed25519_pubkey(skb)
        mc.init(self.repo_path, ska)
        repo = V.GitVarsRepo(self.repo_path)
        mc.join(self.repo_path, ska, pkb, "bob")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])
        name = lambda cid: V.parse_utf8(repo.lens("minds")["atoms"][repo.lens("minds")["cells"][cid].h_slot_name])  # noqa: E731
        doc = mc.explain(self.repo_path, name(r1["decision"]))
        self.assertEqual(len(doc["path"]), 1)
        row = doc["path"][0]
        self.assertEqual((row["status"]["settled"], row["keys"]["threshold"], row["keys"]["counted"], row["keys"]["waiting"]),
                         (False, 2, [f"minds-maintainer {pka.hex()[:8]}"], [f"? {pkb.hex()[:8]}"]))
        self.assertIn(f"waiting for: ? {pkb.hex()[:8]}", mc.explain_text(doc))
        mc.verify_release(self.repo_path, skb, r1["decision"], "bob", checks=lambda *a, **kw: (["test_vars1 OK"], True))
        row = mc.explain(self.repo_path, r1["decision"].hex()[:12])["path"][0]
        self.assertEqual((row["status"]["settled"], row["status"]["grounded"], row["keys"]["counted"], row["keys"]["waiting"]),
                         (True, True, sorted([f"bob {pkb.hex()[:8]}", f"minds-maintainer {pka.hex()[:8]}"]), []))

        # r2 waits for bob; D (1 of 1, the maintainer's) relies on r2: Settled, not Grounded
        _, r2 = mc.release(self.repo_path, ska, "b" * 40, ["test_vars1 OK"])
        atoms: dict[bytes, bytes] = {}
        s = mc.governing_scope(repo)
        d = V.Cell(h_schema=V.H_SCHEMA["decision"], h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/decision/on-r2")),
                   h_payload=self._put_atom(atoms, V.atom_utf8("rests on r2")), h_relies=self._hv(atoms, [r2["decision"]]),
                   slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, self._pol(atoms, 1, [pka])))
        w = V.Cell(h_schema=V.H_SCHEMA["verdict"], h_slot_name=self._put_atom(atoms, V.atom_utf8("minds/decision/on-r2/ok")),
                   h_payload=d.id, h_attests=self._hv(atoms, [d.id]),
                   slots=(V.H_EMPTY, V.H_ATTESTED, self._put_atom(atoms, V.atom_utf8("minds-maintainer"))))
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [d, w], [V.Seal.sign(ska, x.id, s) for x in (d, w)], parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)
        path = mc.explain(self.repo_path, "minds/decision/on-r2")["path"]
        self.assertEqual([(p["name"], p["status"]["settled"], p["status"]["grounded"]) for p in path],
                         [("minds/decision/on-r2", True, False), (name(r2["decision"]), False, False)])
        self.assertIn(f"not Grounded: it relies on {name(r2['decision'])}, which is not Grounded", path[0]["because"])
        self.assertEqual(path[1]["keys"]["waiting"], [f"bob {pkb.hex()[:8]}"], "bob is named by his verdict on r1 now")
        proj = mc.explain(self.repo_path, r2["projection"].hex())["path"][0]
        self.assertEqual((proj["schema"], proj["status"]["settled"], proj["keys"]["counted"], proj["keys"]["waiting"]),
                         ("projection", False, [f"minds-maintainer {pka.hex()[:8]}"], [f"bob {pkb.hex()[:8]}"]))

        # a cell that invalidates r1's first check: r1 is Stale, and the path ends at the check and the edge into it
        check = repo.lens("minds")["cells"][r1["decision"]]
        first = V.parse_hvec(repo.lens("minds")["atoms"][check.h_relies], require_sorted=True)[0]
        atoms = {}
        kill = self._axiom(atoms, "minds/notice/check-failed", "the check failed", invalidates=[first])
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [kill], [V.Seal.sign(ska, kill.id, s)], parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)
        path = mc.explain(self.repo_path, name(r1["decision"]))["path"]
        self.assertEqual([(p["name"], p["status"]["active"], p["status"]["stale"]) for p in path],
                         [(name(r1["decision"]), True, True), (name(first), False, False)])
        self.assertEqual(path[0]["because"], [f"stale: it relies on {name(first)}, which is not live"])
        self.assertEqual(path[1]["because"], ["invalidated: an edge into it from minds/notice/check-failed (effective)"])
        with self.assertRaisesRegex(V.VarsError, "0 cells answer"):
            mc.explain(self.repo_path, "minds/no-such-cell")

        # a release by its commit: 7 or more hex digits of the commit its statement names, in either case. Each lookup
        # is compared, the refusal's words included, so a lookup that fails is a failed assertion and not a crash
        def answer(ref: str) -> str:
            try:
                return mc.explain(self.repo_path, ref)["path"][0]["cell"]
            except V.VarsError as e:
                return str(e).split(": name one")[0]
        self.assertEqual({ref: answer(ref) for ref in ("aaaaaaa", "A" * 12, "a" * 40)},
                         dict.fromkeys(("aaaaaaa", "A" * 12, "a" * 40), r1["decision"].hex()))
        # another commit; too short; longer than a commit and no id's prefix
        self.assertEqual([answer(ref) for ref in ("aaaaaab", "aaaaaa", "a" * 41)],
                         [f"0 cells answer to {ref!r}" for ref in ("aaaaaab", "aaaaaa", "a" * 41)])
        # two releases whose commits share the prefix: both are named and neither is chosen
        mc.release(self.repo_path, ska, "c" * 7 + "0" * 33, ["test_vars1 OK"])
        _, r4 = mc.release(self.repo_path, ska, "c" * 7 + "1" * 33, ["test_vars1 OK"])
        self.assertEqual((answer("ccccccc"), answer("ccccccc1")),
                         ("2 cells answer to 'ccccccc' (minds/release/ccccccc00000, minds/release/ccccccc11111)",
                          r4["decision"].hex()))
        # the command line says a refusal in one line, with the exit code of an uncaught exception
        out = subprocess.run([sys.executable, str(ROOT_DIR / "tools" / "minds_chain.py"), "profile", "zz"],
                             capture_output=True, text=True)
        self.assertEqual((out.returncode, out.stdout, out.stderr.splitlines()[:1]),
                         (1, "", [f"minds_chain: 'zz' is not a full commit id of {ROOT_DIR}"]), out.stderr)
        self.assertEqual(len(out.stderr.splitlines()), 1, out.stderr)


    def test_132_next_names_the_single_act_that_changes_the_most(self) -> None:
        """`minds_chain.py next`: three keys; d1, d2, d3 each have their quorum (alice, bob) but rest on d0, which has
        alice's alone. An ACCEPT on d0 by bob or by carol, or the seal of either on alice's verdict, settles d0 and
        grounds all four: `next` lists those four acts first, radius 4. A withdrawal takes one cell, and none where the
        key still counts under another verifier id; a seal on an INVALID verdict that names bob's verifier id takes
        bob's endorsement of d1 (a verifier id is free text, and the seal is bob's); carol's seal on alice's verdict on
        f counts for nothing, her own INVALID under that id having withdrawn her; an ACCEPT by a key e's policy does not
        name counts for nothing; bob's seal on the release's projection settles it; a seal that latches an edge into d3
        is read through the gate. Every seal of every key on every cell, and an ACCEPT by every key on every decision,
        agrees with the gate (`next --check --every`), both ways; at an admission threshold of 2 one key still admits
        its new verdict (§3 check 3), for `next` as for the gate."""
        mc = self._minds_chain()
        ska, skb, skc = b"\x07" * 32, b"\x08" * 32, b"\x09" * 32
        pka, pkb, pkc = (V.ed25519_pubkey(k) for k in (ska, skb, skc))
        mc.init(self.repo_path, ska)
        mc.join(self.repo_path, ska, pkb, "bob")
        mc.join(self.repo_path, ska, pkc, "carol")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])
        repo = V.GitVarsRepo(self.repo_path)
        s = mc.governing_scope(repo)
        atoms: dict[bytes, bytes] = {}
        pol2 = self._pol(atoms, 2, [pka, pkb, pkc])
        put = lambda t: self._put_atom(atoms, V.atom_utf8(t))  # noqa: E731

        def decision(name: str, relies: list, pol: bytes = pol2) -> V.Cell:
            return V.Cell(h_schema=V.H_SCHEMA["decision"], h_slot_name=put(f"minds/decision/{name}"), h_payload=put(name),
                          h_relies=self._hv(atoms, sorted(relies)) if relies else V.H_EMPTY,
                          slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, pol))

        def verdict(d: V.Cell, vid: str, ok: bool = True) -> V.Cell:
            return V.Cell(h_schema=V.H_SCHEMA["verdict"],
                          h_slot_name=put(f"{V.parse_utf8(atoms[d.h_slot_name])}/{vid}/{'ok' if ok else 'invalid'}"),
                          h_payload=d.id, h_attests=self._hv(atoms, [d.id]),
                          slots=(V.H_EMPTY, V.H_ATTESTED if ok else V.H_VERDICT_INVALID, put(vid)))
        d0 = decision("d0", [])
        ds = [decision(f"d{i}", [d0.id]) for i in (1, 2, 3)]
        e = decision("e", [], self._pol(atoms, 2, [pka, pkb]))  # carol is not on e's policy
        f = decision("f", [])
        va0, vaf = verdict(d0, "alice"), verdict(f, "alice")
        vs = [(verdict(d, "alice"), ska) for d in ds] + [(verdict(d, "bob"), skb) for d in ds]
        again = verdict(ds[0], "alice-again")  # alice counts for d1 under two verifier ids
        cross = verdict(ds[0], "bob", ok=False)  # carol's INVALID on d1, naming bob's verifier id: it withdraws only carol
        own = verdict(f, "alice", ok=False)  # carol's INVALID on f under alice's id: it withdraws carol there
        z = self._axiom(atoms, "minds/notice/d3-wrong", "d3 is wrong", invalidates=[ds[2].id])  # alice's: 1 of d3's 2
        new = [(d0, ska), *[(d, ska) for d in ds], (e, ska), (f, ska), (va0, ska), (verdict(e, "alice"), ska),
               (vaf, ska), *vs, (again, ska), (cross, skc), (own, skc), (z, ska)]
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [x for x, _ in new], [V.Seal.sign(k, x.id, s) for x, k in new],
                                        parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)

        doc = mc.next_acts(self.repo_path)
        hx = lambda x: x.id.hex() if isinstance(x, V.Cell) else x.hex()  # noqa: E731
        rows = {(r["act"], r["key"], r["cell"]): r for r in doc["acts"]}
        flips = lambda act, key, cell: [(f["cell"], f["bit"], f["after"])  # noqa: E731
                                        for f in rows.get((act, key.hex(), hx(cell)), {}).get("flips", [])]
        four = {(hx(d0), "settled"), (hx(d0), "grounded"), *((hx(d), "grounded") for d in ds)}
        top = [(r["act"], r["key"], r["cell"], r["radius"], r["gains"], r["losses"],
                frozenset((f["cell"], f["bit"]) for f in r["flips"])) for r in doc["acts"][:4]]
        self.assertEqual(sorted(top), sorted((act, k.hex(), hx(x), 4, 5, 0, frozenset(four))
                                             for act, x in (("attest", d0), ("cosign", va0)) for k in (pkb, pkc)),
                         "the acts that ground d0 and all above it, first")
        self.assertEqual([r["radius"] for r in doc["acts"][4:] if r["radius"] >= 4], [])
        # a withdrawal takes one cell: d2 counts alice and bob, two of two; on d1 alice counts under two ids
        self.assertEqual((flips("withdraw", pka, ds[1]), rows.get(("withdraw", pka.hex(), hx(ds[1])), {}).get("verifier")),
                         ([(hx(ds[1]), "settled", False)], "alice"))
        self.assertEqual(flips("withdraw", pka, ds[0]), [], "alice still counts for d1 under alice-again")
        # bob's seal on carol's INVALID verdict under bob's verifier id withdraws bob from d1
        self.assertEqual(flips("cosign", pkb, cross), [(hx(ds[0]), "settled", False)])
        # carol's seal on alice's verdict on f: withdrawn by her own INVALID under that id, it settles nothing
        self.assertEqual(flips("cosign", pkc, vaf), [])
        self.assertEqual(flips("cosign", pkb, vaf), [(hx(f), "grounded", True), (hx(f), "settled", True)])
        # bob's seal on the release's projection, and his ACCEPT on the release: each settles and grounds one cell
        self.assertEqual(len(flips("witness", pkb, r1["projection"])), 2)
        self.assertEqual(len(flips("attest", pkb, r1["decision"])), 2)
        # bob's seal on z latches its edge into d3 (2 of d3's policy): read through the gate, d3 stops standing
        self.assertIn((hx(ds[2]), "active", False), flips("seal", pkb, z))
        # one actor's acts only, by its name or its key; a name two keys give is refused with both: carol's verdicts
        # name bob's and alice's verifier ids once each, and the tie names her alice
        self.assertEqual({r["key"] for r in mc.next_acts(self.repo_path, "bob")["acts"]}, {pkb.hex()})
        self.assertEqual({r["key"] for r in mc.next_acts(self.repo_path, pkc.hex()[:8])["acts"]}, {pkc.hex()})
        with self.assertRaises(V.VarsError) as refused:
            mc.next_acts(self.repo_path, "alice")
        self.assertEqual((str(refused.exception).startswith("2 roster keys answer to 'alice' ("),
                          pka.hex()[:8] in str(refused.exception), pkc.hex()[:8] in str(refused.exception)),
                         (True, True, True), str(refused.exception))
        lens = repo.lens("minds")
        name = lambda x: V.parse_utf8(lens["atoms"][lens["cells"][x].h_slot_name])  # noqa: E731
        self.assertEqual([w["name"] for w in doc["waiting"]],
                         sorted(["minds/decision/d0", "minds/decision/e", "minds/decision/f", name(r1["decision"]),
                                 name(r1["projection"])]))
        self.assertIn("5 cells wait for an answer", mc.next_text(doc))
        # both ways: every seal of every key on every cell, every ACCEPT and every withdrawal, against the gate
        check = mc.next_check(self.repo_path, every=True)
        self.assertEqual(check["differ"], [])
        L = repo.lens("minds")
        judged = [d for d in L["evaluators"] if L["cells"][d].h_schema == V.H_SCHEMA["decision"]]
        every = (sum(1 for x in L["cells"] for k in (pka, pkb, pkc) if k not in L["cumulative_endorsers"].get(x, set()))
                 + 3 * len(judged)
                 + sum(len({L["cells"][w].slots[2] for w, ks in L["counted_witnesses"][d].items() if k in ks})
                       for d in judged for k in (pka, pkb, pkc)))
        self.assertEqual(check["acts"], every, "every seal of every key on every cell, an ACCEPT and each withdrawal")
        self.assertGreater(check["read_by_the_gate"], 0)
        # the check sees a reading that is wrong: one that says no act changes anything differs on the decisive ones
        real = mc.NextTip.predict
        mc.NextTip.predict = lambda self, act: {"refused": False, "flips": {}}
        try:
            blind = mc.next_check(self.repo_path)
        finally:
            mc.NextTip.predict = real
        self.assertEqual({(x["act"], x["key"], x["cell"]) for x in blind["differ"]} >= {
            ("attest", pkb.hex(), hx(d0)), ("cosign", pkc.hex(), hx(va0))}, True)
        # at admission 2 of 3 one key still admits a cell; the threshold is a latch's, not an admission's
        mc.set_threshold(self.repo_path, [ska, skb], 2)
        t = mc.NextTip(self.repo_path)
        attests = [a for a in t.menu() if a["act"] in ("attest", "withdraw")]
        self.assertEqual((t.adm[0], bool(attests), {t.predict(a)["refused"] for a in attests}), (2, True, {False}))
        self.assertEqual(mc.next_check(self.repo_path)["differ"], [])

    def test_133_power_over_grounded_is_the_strongest_blow_through_the_gate(self) -> None:
        """The `grounded` row of `GitVarsRepo.power` (proofs/Vars1/Cut.lean) against the gate. Four small chains, every
        quorum 2 of a, b, c, the decisions owner-tier so that no one key latches an edge into one. For every coalition,
        every single move of its own through the real gate (an edge of each kind into each cell, an INVALID verdict
        under each verifier id, a fresh ATTESTED verdict on each decision), and two moves of everything at once: the
        strongest blow (every edge and every withdrawal in one commit) and the strongest gain (a fresh verdict on
        every decision). A coalition takes Grounded away, or gives it, by some move exactly when the row says so, and
        where the row says it can, the move of everything at once does it. In `illusion` the key a endorses nothing
        D counts and takes Grounded from it all the same (`illusion_of_quorum`); in `apart` no single move of a does,
        and the strongest blow does; in `gain` Settled would let a settle D alone, and Grounded needs c, or a and b."""
        names = ("a", "b", "c")
        coalitions = [c for n in range(1, 4) for c in combinations(names, n)]
        worlds = {  # who attests d1 and d2; D's witnesses: (key, the decision it relies on); who filed d1, if not owner
            "illusion": ("ab", "ac", (("b", "d1"), ("c", "d2")), None),
            "robust": ("abc", "ac", (("b", "d1"), ("c", "d1")), None),
            "apart": ("ab", "ac", (("b", "d1"), ("c", "d2"), ("a", None)), None),
            "gain": ("a", "ac", (("b", "d1"),), None),
            "evict": ("ab", "", (("b", "d1"), ("a", "d1")), "c"),
        }

        def build(tag, att1, att2, wits, filer):
            """A verdict on d1 or d2 is filed by the last key that attests it and sealed later by the others, which
            can then only withdraw it: retiring a verdict takes one that filed it. With `filer`, d1 is provisional and
            filed by that key alone, which can retire it."""
            ch = self._small(tag, adm=2, acc=2)
            at: dict[bytes, bytes] = {}
            pol = ch.policy(at, 2, names)
            ds = {n: ch.decision(n, at, pol, tier=V.H_PROVISIONAL if n == "d1" and filer else V.H_OWNER)
                  for n in ("d1", "d2", "D")}
            ch.commit(at, list(ds.values()), [(m, x) for x in ds.values() for m in
                                              ((filer,) if x is ds["d1"] and filer else ("a", "b"))])
            at, vs, later = {}, [], []
            for n, att in (("d1", att1), ("d2", att2)):
                for m in att:
                    v = ch.verdict(f"u-{n}-{m}", at, ds[n].id, V.H_ATTESTED, f"{n}-{m}")
                    vs.append((att[-1], v))
                    later += [(m, v)] if m != att[-1] else []
            vs += [(m, ch.verdict(f"w-{m}", at, ds["D"].id, V.H_ATTESTED, f"D-{m}", relies=[ds[on].id] if on else ()))
                   for m, on in wits]
            ch.commit(at, [v for _, v in vs], vs)
            if later:
                ch.commit({}, [], later)
            vids = {v.id: f"{n}-{m}" for n, att in (("d1", att1), ("d2", att2)) for m in att
                    for _, v in vs if v.slots[2] == V.sha256(V.atom_utf8(f"{n}-{m}"))}
            vids.update({v.id: f"D-{m}" for m, _ in wits for _, v in vs if v.slots[2] == V.sha256(V.atom_utf8(f"D-{m}"))})
            return ch, ds, [v for _, v in vs], vids

        def notice(ch, kind, target, step):
            at: dict[bytes, bytes] = {}
            base = ch.axiom(f"notice-{kind}-{target.id.hex()[:8]}-{step}", at)
            edge = ch.put(at, V.atom_hvec([target.id]))
            if kind == "invalidates":
                return [V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_invalidates=edge)], at
            return [V.Cell(base.h_schema, base.h_slot_name, base.h_payload, h_retires=edge,
                           h_loss=ch.put(at, V.atom_utf8("retired")))], at

        def moves(ch, ds, vs, vids, step):
            """(single moves, the strongest blow, the strongest gain), each as (cells, atoms)."""
            singles = []
            for target in [*ds.values(), *vs]:
                for kind in ("invalidates", "retires"):
                    singles.append(notice(ch, kind, target, step))
            withdrawals = []
            for v in vs:
                at = {}
                vid = vids[v.id]
                withdrawals.append(([ch.verdict(f"inv-{vid}-{step}", at, v.h_payload, V.H_VERDICT_INVALID, vid)], at))
            attests = []
            for n, d in ds.items():
                at = {}
                attests.append(([ch.verdict(f"att-{n}-{step}", at, d.id, V.H_ATTESTED, f"fresh-{n}-{step}")], at))

            def joined(parts):
                cells, at = [], {}
                for c, a in parts:
                    cells += c
                    at.update(a)
                return cells, at

            return singles + withdrawals + attests, joined(singles + withdrawals), joined(attests)

        seen = {"lose": 0, "gain": 0, "only_at_once": 0}
        for tag, (att1, att2, wits, filer) in worlds.items():
            ch, ds, vs, vids = build(tag, att1, att2, wits, filer)
            D = ds["D"]
            table = ch.repo.power(ch.scope, D.id)
            row = table["grounded"]
            self.assertTrue(row["exact"], tag)
            rel = {on for _, on in wits if on}
            self.assertEqual(row["frame"], 1 + len(wits) + len(rel) + sum(len({"d1": att1, "d2": att2}[n]) for n in rel))
            before = bool(ch.lens()["grounded"][D.id])
            tip0 = ch.tip
            for co in coalitions:
                keyset = sorted(PK[m].hex() for m in co)
                wins = lambda rows: any(set(r) <= set(keyset) for r in rows)  # noqa: E731
                singles, blow, gain = moves(ch, ds, vs, vids, 0)
                reached = {"lose": False, "gain": False}
                by_single = False
                for i, (cells, at) in enumerate([*singles, blow, gain]):
                    seals = [V.Seal.sign(SK[m], c.id, ch.s.id) for c in cells for m in co]
                    cand = ch.repo.build_candidate_commit(ch.scope, at, cells, seals, parent_commit=tip0)
                    try:
                        ch.repo._check_commit(ch.scope, cand, tip0)
                    except V.VarsError:
                        self.assertLess(i, len(singles), (tag, co, "a move of everything at once is refused"))
                        continue
                    now = bool(ch.repo.lens(ch.scope, at=cand)["grounded"][D.id])
                    hit = {"lose": before and not now, "gain": (not before) and now}
                    reached = {k: reached[k] or hit[k] for k in reached}
                    by_single |= i < len(singles) and (hit["lose"] or hit["gain"])
                    if i == len(singles):
                        self.assertEqual(hit["lose"], wins(row["lose"]), (tag, co, "the strongest blow"))
                    if i == len(singles) + 1:
                        self.assertEqual(hit["gain"], wins(row["gain"]), (tag, co, "the strongest gain"))
                for eff in ("lose", "gain"):
                    self.assertEqual((tag, co, eff, wins(row[eff])), (tag, co, eff, reached[eff]))
                    seen[eff] += reached[eff]
                seen["only_at_once"] += (reached["lose"] or reached["gain"]) and not by_single
            a = [PK["a"].hex()]
            if tag == "illusion":  # a endorses nothing D counts, so Settled is out of its reach; Grounded is not
                self.assertTrue(before)
                self.assertNotIn(a, table["lose_settled"])
                self.assertIn(a, row["lose"])
            if tag == "robust":
                self.assertNotIn(a, row["lose"])
            if tag == "apart":
                self.assertIn(a, row["lose"])
            if tag == "gain":
                self.assertIn(a, table["gain_settled"])
                self.assertEqual(sorted(map(sorted, row["gain"])),
                                 sorted([[PK["c"].hex()], sorted([PK["a"].hex(), PK["b"].hex()])]))
            if tag == "evict":  # c endorses nothing and files d1, which it retires alone
                self.assertIn([PK["c"].hex()], row["lose"])
            if tag == "illusion":  # an edge already into the frame: attacking it could bring a cell back
                at = {}
                n = ch.axiom("notice-w", at)
                n = V.Cell(n.h_schema, n.h_slot_name, n.h_payload, h_invalidates=ch.put(at, V.atom_hvec([vs[-1].id])))
                ch.commit(at, [n], [("a", n)])
                self.assertFalse(ch.repo.power(ch.scope, D.id)["grounded"]["exact"])
        for eff, n in seen.items():
            self.assertGreater(n, 0, f"the search never reached {eff}")

    def test_134_the_browser_verifier_answers_as_this_file_does(self) -> None:
        """verify/minds_verify.mjs, the verifier a browser runs (site/), is a second implementation held to
        verify/minds_verify.py by verify/vectors.json (tools/verify_vectors.py): every input the offline verifier's
        tests give it (command lines with their files, calls, kernel inputs), bundles spoiled as text and as seals, and
        the live chain's published bundles, each with this file's answer. The Python file still gives every recorded
        answer; the JavaScript file, alone in a fresh folder under Node and importing nothing, gives the same bytes for
        each: exit code, stdout and stderr of a command line, a call's result or its refusal's class and words. A short
        or empty run is no agreement. The page reads with it and draws text as text, under `script-src 'self'`."""
        import importlib.util
        from collections import Counter
        spec = importlib.util.spec_from_file_location("verify_vectors", ROOT_DIR / "tools" / "verify_vectors.py")
        VV = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(VV)
        doc = json.loads((ROOT_DIR / "verify" / "vectors.json").read_text())
        vectors = doc["vectors"]
        self.assertEqual(doc["tests"], list(VV.OFFLINE_TESTS))
        for t in VV.OFFLINE_TESTS:
            self.assertTrue(callable(getattr(self, t, None)), f"{t} is not a test of this file")
        self.assertEqual(VV.check(), [], "minds_verify.py answers a vector otherwise than verify/vectors.json: export again")

        # What the vectors ask: every verdict and refusal, from every recorded test, the spoiled bytes and the live chain
        codes = Counter(v["answer"]["code"] for v in vectors if v["kind"] == "command")
        self.assertTrue(all(codes[c] for c in (0, 1, 2, 4)), codes)
        self.assertEqual(codes[3], 0, "a vector crashed the Python file")
        raised = Counter(v["answer"].get("raised") for v in vectors if v["kind"] != "command")
        self.assertTrue(raised[None] and raised["VarsError"], raised)
        sources = {v["source"] for v in vectors}
        self.assertEqual(set(VV.OFFLINE_TESTS) - sources, set(), "a recorded test gave the verifier nothing")
        self.assertIn("live", sources)
        self.assertGreater(sum(s.startswith("spoiled: seal") for s in sources), 4)
        self.assertTrue(any(v["kind"] == "command" and "--kernel" in v["argv"] and v["answer"]["code"] == 0 for v in vectors))

        # The module alone: no import but Node's own, behind the command line
        src = (ROOT_DIR / "verify" / "minds_verify.mjs").read_text()
        self.assertEqual(re.findall(r"^\s*import\b.*$", src, re.M), [])
        self.assertEqual(sorted(set(re.findall(r'import\("([^"]+)"\)', src))), ["node:fs/promises", "node:url"])
        self.assertEqual(re.search(r'KNOWN_RULES_TABLE = `\n(.*?)`;', src, re.S).group(1),
                         V._MV.KNOWN_RULES_TABLE.lstrip("\n"), "both files interpret the same rules identities")
        fresh = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, fresh, True)
        for name in ("minds_verify.mjs", "check_vectors.mjs", "vectors.json"):
            shutil.copy(ROOT_DIR / "verify" / name, fresh / name)
        node = shutil.which("node")
        self.assertIsNotNone(node, "the JavaScript verifier is checked under Node")
        env = {"PATH": str(Path(node).parent)}
        out = subprocess.run([node, "check_vectors.mjs", "vectors.json"], cwd=fresh, env=env, capture_output=True, text=True)
        self.assertEqual(out.stderr, "")
        report = json.loads(out.stdout.strip().splitlines()[-1])
        self.assertEqual((out.returncode, report["vectors"], report["answered"], report["differences"]),
                         (0, len(vectors), len(vectors), 0), json.dumps(report["first"], indent=1)[:3000])

        # And as a reader runs it: Node on the file, the live bundles on disk, the keys that endorsed the published
        # release and witnessed its projection pinned (the page's default); pinning a key that did not is a veto
        lives = [v for v in vectors if v["source"] == "live" and v["argv"][0] == "verify-attestation"]
        live = next(v for v in lives if v["answer"]["code"] == 0)
        self.assertTrue(any(v["answer"]["code"] == 1 for v in lives), "no live pin was shown to veto")
        blobs = {h: (bytes.fromhex(t[4:]) if t.startswith("hex:") else t.encode()) for h, t in doc["blobs"].items()}
        for name, h in live["files"].items():
            (fresh / name).write_bytes(blobs[h])
        got = subprocess.run([node, "minds_verify.mjs", *live["argv"]], cwd=fresh, env=env, capture_output=True, text=True)
        self.assertEqual({"code": got.returncode, "stdout": got.stdout, "stderr": got.stderr}, live["answer"])

        # The page: scripts of its own origin only, text drawn as text, the verifier it serves is this one
        html = (ROOT_DIR / "site" / "index.html").read_text()
        csp = re.search(r'http-equiv="Content-Security-Policy" content="([^"]+)"', html).group(1)
        self.assertIn("script-src 'self' 'wasm-unsafe-eval';", csp)  # WebAssembly may compile; JavaScript eval may not
        self.assertEqual(re.findall(r"'unsafe-[a-z-]+'|'wasm-unsafe-eval'", csp), ["'wasm-unsafe-eval'"])
        self.assertEqual(re.findall(r"<script\b[^>]*>", html), ['<script type="module" src="page.mjs">'])
        page = (ROOT_DIR / "site" / "page.mjs").read_text()
        for sink in ("innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function"):
            self.assertNotIn(sink, page)
        self.assertIn('from "./minds_verify.mjs"', page)
        # "since your last visit": cell by cell, what the projection's bits gained and lost (site/since.mjs)
        js = ("const m = await import(process.argv[1]); process.stdout.write(JSON.stringify(m.statusChanges("
              "{a: {accepted: false, stale: true}, b: {accepted: true}, g: {accepted: true}},"
              " {a: {accepted: true, stale: false}, b: {accepted: true, stale: false}, n: {accepted: false}})))")   # b: a bit unknown before reads false
        got = subprocess.run([node, "--input-type=module", "-e", js, (ROOT_DIR / "site" / "since.mjs").as_uri()],
                             capture_output=True, text=True)
        self.assertEqual(json.loads(got.stdout or "null"), {"same": 1, "changed": [{"cid": "a", "gained": ["accepted"], "lost": ["stale"]}],
                                                            "added": ["n"], "gone": ["g"]}, got.stderr)

    def _warrant_checker(self):
        import importlib.util
        folder = ROOT_DIR / "experiments" / "warrant-checker"
        spec = importlib.util.spec_from_file_location("warrant_checker_run", folder / "run.py")
        run = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(run)
        return folder, run.VEC, run

    def test_135_a_warrant_checker_runs_as_a_metered_rules_module(self) -> None:
        """Experiment 6a (experiments/warrant-checker/README.md): warrant's check of a record's body against its schema
        (engine._schema_problem and _body_problem at the pinned commit), written again as a no_std wasm module and run
        under meter.py, answers every recorded vector as warrant's own Python does, byte for byte: the code of the return
        statement the engine took, the reason's text, or the refusal. The vectors hold every schema and every body the
        engine checks in warrant's store at the pin, this repository's store, those records changed one way at a time,
        edges (Python's == in a guard's match, code point order against UTF-16 order, the Unicode edges of an actor id)
        and bytes jcs.loads refuses. A short or one-sided set is no agreement. With MINDS_WARRANT_CHECKER_WASM, a mutant
        built by tools/run_mutants.py is the module asked."""
        from collections import Counter
        folder, VEC, _ = self._warrant_checker()
        module = Path(os.environ.get("MINDS_WARRANT_CHECKER_WASM") or VEC.MODULE)
        doc = VEC.load()
        self.assertEqual((doc["format"], doc["warrant"]["commit"], doc["unicode"]), (VEC.FORMAT, VEC.PIN, "17.0.0"))
        diffs, steps = VEC.check(module, doc)
        first = [{**doc["vectors"][i], "expected": want, "got": got} for i, want, got in diffs[:3]]
        self.assertEqual(len(diffs), 0, json.dumps(first, ensure_ascii=False)[:3000])
        self.assertEqual(len(steps), len(doc["vectors"]))

        # the comparison bites: the module with one byte of every output's first bytes changed differs on every output
        changed = bytearray(VEC.MODULE.read_bytes())
        self.assertEqual(changed.count(b'{"code":"'), 1)
        changed[changed.index(b'{"code":"') + 2] ^= 1
        control = Path(tempfile.mkdtemp()) / "changed.wasm"
        self.addCleanup(shutil.rmtree, control.parent, True)
        control.write_bytes(bytes(changed))
        self.assertEqual(len(VEC.check(control, doc)[0]), sum("out" in v for v in doc["vectors"]))

        # what the vectors ask: every return statement, every refusal, from every source
        codes = Counter(json.loads(v["out"])["code"] if "out" in v else v["refusal"] for v in doc["vectors"])
        for c in ("counted", "not-counted", *VEC.BODY_CODES, VEC.NOT_CANONICAL, VEC.NOT_AN_INPUT, VEC.NOT_ASKED):
            self.assertGreater(codes[c], 0, f"no vector reaches {c}")
        sources = Counter(v["source"] for v in doc["vectors"])
        self.assertEqual(set(sources), {"live", "live-minds", "mutation", "edge", "jcs"})
        self.assertEqual(sources["live"], doc["warrant"]["checked"] - doc["warrant"]["unpaired"])
        self.assertGreater(sources["live"], 1800)

    def test_136_a_metered_run_is_named_by_hashes_and_anyone_reruns_it(self) -> None:
        """A run of the warrant checker is a statement (experiments/warrant-checker/run.py) naming the module and the
        input by SHA-256, the budget, the steps and the result's digest. Rerun, it gives the same bytes. A module
        changed in one byte is another module: the statement does not count for it. A budget one step short gives
        `exhausted`, never a verdict, and the run's own steps give the output. A trap is a fault, told apart from the
        refusal the checker gives the same input. The committed modules are the pinned ones."""
        folder, VEC, run = self._warrant_checker()
        module, variant = VEC.MODULE.read_bytes(), (folder / "checker-fault-variant.wasm").read_bytes()
        self.assertEqual(hashlib.sha256(module).hexdigest(), VEC.MODULE_SHA256)
        self.assertEqual(hashlib.sha256(variant).hexdigest(), VEC.FAULT_VARIANT_SHA256)
        live = next(v for v in VEC.load()["vectors"] if v["source"] == "live" and v["in"].startswith('{"record"'))
        raw = VEC.raw_of(live)

        stated = run.statement(module, raw)
        doc = json.loads(stated)
        self.assertEqual((doc["module"], doc["input"], doc["budget"], doc["result"]["kind"]),
                         (VEC.MODULE_SHA256, hashlib.sha256(raw).hexdigest(), VEC.BUDGET, "output"))
        self.assertEqual(doc["result"]["sha256"], hashlib.sha256(b"O" + live["out"].encode()).hexdigest())
        self.assertEqual(run.rerun(stated, module, raw)[0], 0)
        self.assertEqual(run.statement(module, raw), stated)
        forged = json.dumps(dict(doc, steps=doc["steps"] + 1), sort_keys=True, separators=(",", ":")).encode() + b"\n"
        self.assertEqual(run.rerun(forged, module, raw)[0], 1)
        # the result's encoding is the one a decision's digests hash (vars1.RulesResult.encode)
        for result, rr in (("E-2", V.RulesResult("refusal", code=-2)), ("X", V.RulesResult("exhausted")),
                           ("T", V.RulesResult("fault")), ("6869", V.RulesResult("output", output=b"hi"))):
            self.assertEqual(run.encode(result), (rr.kind, rr.encode()))
        self.assertEqual(json.loads(run.statement(module, b"[]"))["result"]["sha256"],
                         hashlib.sha256(V.RulesResult("refusal", code=-2).encode()).hexdigest())

        changed = bytearray(module)
        changed[changed.index(b"verdict") + 6] ^= 1
        code, why = run.rerun(stated, bytes(changed), raw)
        self.assertEqual(code, 2, why)
        self.assertIn("not counted: the module hashes to", why)
        self.assertNotEqual(json.loads(run.statement(bytes(changed), raw))["result"], doc["result"])
        self.assertEqual(run.rerun(stated, module, raw + b" ")[0], 2)

        steps = doc["steps"]
        short = json.loads(run.statement(module, raw, steps - 1))
        exact = json.loads(run.statement(module, raw, steps))
        self.assertEqual((short["result"]["kind"], short["steps"]), ("exhausted", steps - 1))
        self.assertEqual(short["result"]["sha256"], hashlib.sha256(b"X").hexdigest())
        self.assertEqual((exact["result"], exact["steps"]), (doc["result"], steps))
        self.assertEqual(json.loads(run.statement(module, raw, 0))["result"]["kind"], "exhausted")

        refused = json.loads(run.statement(module, b"!" + raw))
        trapped = json.loads(run.statement(variant, b"!" + raw))
        self.assertEqual(refused["result"], {"kind": "refusal",
                                             "sha256": hashlib.sha256(b"E" + struct.pack("<i", -1)).hexdigest()})
        self.assertEqual(trapped["result"], {"kind": "fault", "sha256": hashlib.sha256(b"T").hexdigest()})
        self.assertEqual(json.loads(run.statement(variant, raw))["result"], doc["result"])

    def test_137_the_warrant_checker_builds_to_its_pin(self) -> None:
        """experiments/warrant-checker/ built with its pinned toolchain (Rust 1.100.0) gives the committed module byte
        for byte, and with `fault-variant` the committed variant: the hash a statement names is the source's."""
        folder, VEC, _ = self._warrant_checker()
        cargo = shutil.which("cargo")
        if cargo is None:
            if os.environ.get("CI") == "true":
                self.fail("cargo is not installed on this runner; CI must rebuild the module it pins")
            self.skipTest("cargo is not installed")
        for features, pinned in (((), VEC.MODULE_SHA256), (("--features", "fault-variant"), VEC.FAULT_VARIANT_SHA256)):
            target = Path(tempfile.mkdtemp())
            self.addCleanup(shutil.rmtree, target, True)
            b = subprocess.run([cargo, "build", "--release", "--target", "wasm32-unknown-unknown", *features],
                               cwd=folder, capture_output=True, text=True, env=dict(os.environ, CARGO_TARGET_DIR=str(target)))
            self.assertEqual(b.returncode, 0, b.stderr[-2000:])
            built = (target / "wasm32-unknown-unknown" / "release" / "warrant_checker.wasm").read_bytes()
            self.assertEqual(hashlib.sha256(built).hexdigest(), pinned, features)

    def _git(self, *args: str, stdin: str = "") -> str:
        return subprocess.run(["git", "-C", str(self.repo_path), *args], input=stdin, capture_output=True, text=True,
                              check=True).stdout.strip()

    def _cosign_chain(self, mc, members: str = "abp", threshold: int = 2) -> V.GitVarsRepo:
        """A chain of the live shape: the maintainer m and `members` (b is the witness), at admission and acceptance
        `threshold`."""
        mc.init(self.repo_path, SK["m"])
        for k in members:
            mc.join(self.repo_path, SK["m"], PK[k], k)
        mc.set_threshold(self.repo_path, SK["m"], threshold)
        return V.GitVarsRepo(self.repo_path)

    def test_138_the_witness_cosigns_a_raise_of_the_threshold_after_its_window_unless_vetoed(self) -> None:
        """M2 (the owner's yes, 2026-11-13): at a threshold of 2 a rotation needs two seals, and the witness gives the second
        to a raise of the threshold another member proposed, once it first saw it COSIGN_WINDOW ago and nobody vetoed it.
        The first sight is in the witness's own signed ledger, a veto once seen stays, a withdrawn proposal starts its
        window again, and the gate still decides. Six members, so a majority (4) leaves room for two raises."""
        mc = self._minds_chain()
        repo = self._cosign_chain(mc, "abpqc")
        W, T0 = mc.COSIGN_WINDOW, 1_800_000_000
        outsider = b"\x0b" * 32

        def cosign(now: int) -> list:
            return [r["outcome"] for r in mc.cosign(self.repo_path, SK["b"], now=now)]

        def named(commit: str) -> str:
            (name,) = [n for n, oid in mc._refs(self.repo_path, mc.PROPOSALS).items() if oid == commit]
            return name

        def propose(threshold: int, *sealers: str) -> str:
            tip = repo.ref_commit("minds")
            try:
                commit = mc.set_threshold(self.repo_path, [SK[k] for k in sealers], threshold, propose=True)
            except V.VarsError as e:
                self.fail(f"a proposal goes to no gate, so no quorum refuses it: {e}")
            self.assertEqual(repo.ref_commit("minds"), tip)
            return named(commit)

        # a veto: a ref of that name, from anyone; once seen it stays, though its ref goes and the proposal is made again
        tip = repo.ref_commit("minds")
        cv = propose(4, "m")
        self.assertEqual(cosign(T0), ["WAITING"])
        row = {p["cell"]: p for p in mc.status(self.repo_path)["proposals"]}.get(cv, {})
        self.assertEqual((row.get("vetoed"), row.get("seen_by", {}).get(PK["b"].hex())),
                         (False, {"seen": T0, "cosign_from": T0 + W, "vetoed": False}),
                         "status shows the proposal, who first saw it and from when its cosign may come")
        self._git("update-ref", mc.VETOES + cv, tip)
        self.assertTrue({p["cell"]: p for p in mc.status(self.repo_path)["proposals"]}[cv]["vetoed"], "and its veto")
        self.assertEqual(cosign(T0 + W), ["VETOED"])
        self._git("update-ref", "-d", mc.VETOES + cv)
        self._git("update-ref", "-d", mc.PROPOSALS + cv)
        self.assertEqual(cosign(T0 + W + 1), [])
        self.assertEqual(propose(4, "m"), cv)
        self.assertEqual(cosign(T0 + 3 * W), ["VETOED"])
        self.assertEqual(mc.read_ledger(self.repo_path, PK["b"]), {cv: {"seen": T0, "vetoed": True}})
        self._git("update-ref", "-d", mc.PROPOSALS + cv)
        self.assertEqual(repo.ref_commit("minds"), tip)

        # proposed, not admitted: alone, its one seal is refused by the gate at a threshold of 2
        T1 = T0 + 4 * W
        c1 = propose(3, "m")
        p1 = mc._refs(self.repo_path, mc.PROPOSALS)[c1]
        with self.assertRaisesRegex(V.VarsError, "admission quorum"):
            repo.admit_and_advance("minds", p1, expected_old=tip)

        # only a member cosigns, and none on a fork of what it sealed
        with self.assertRaisesRegex(V.VarsError, "not on the roster"):
            mc.cosign(self.repo_path, outsider, now=T1)
        self._git("update-ref", mc.witnessed_ref(PK["b"]), p1)  # a tip the chain does not descend from
        with self.assertRaisesRegex(V.VarsError, "sign a fork"):
            mc.cosign(self.repo_path, SK["b"], now=T1)
        self._git("update-ref", "-d", mc.witnessed_ref(PK["b"]))

        # the first sight starts the window, and a later sight does not move it
        self.assertEqual(cosign(T1), ["WAITING"])
        self.assertEqual(mc.read_ledger(self.repo_path, PK["b"])[c1], {"seen": T1, "vetoed": False})
        self.assertEqual(cosign(T1 + W - 1), ["WAITING"])
        self.assertEqual(repo.ref_commit("minds"), tip)

        # the ledger counts only under the witness's own signature: another key's, or its own with an earlier sight
        mine = self._git("rev-parse", mc.cosign_ref(PK["b"]))
        mc.write_ledger(self.repo_path, SK["a"], {c1: {"seen": T1 - W, "vetoed": False}})
        empty = self._git("mktree")
        message = self._git("cat-file", "commit", mine).split("\n\n", 1)[1]
        self.assertIn(f'"seen":{T1},', message)
        for forged in (self._git("rev-parse", mc.cosign_ref(PK["a"])),
                       self._git("commit-tree", empty, "-m", message.replace(f'"seen":{T1},', f'"seen":{T1 - W},'))):
            self._git("update-ref", mc.cosign_ref(PK["b"]), forged)
            with self.assertRaisesRegex(V.VarsError, "not signed by this key"):
                mc.cosign(self.repo_path, SK["b"], now=T1 + W - 1)
        self._git("update-ref", mc.cosign_ref(PK["b"]), mine)
        self.assertEqual(repo.ref_commit("minds"), tip)

        # at the window's end: sealed by the proposer and the witness, admitted by the gate, and gone from the ledger
        self.assertEqual(cosign(T1 + W), ["COSIGNED"])
        self.assertEqual(mc.thresholds(repo), (3, 3))
        _, cells, seals = repo.read_cas_tree(repo.ref_commit("minds"))
        self.assertEqual({x.actor_pubkey for x in seals.values() if x.h_target.hex() == c1}, {PK["m"], PK["b"]})
        self.assertEqual(mc.read_ledger(self.repo_path, PK["b"]), {cv: {"seen": T0, "vetoed": True}})
        self.assertEqual(cosign(T1 + W + 1), ["ON_CHAIN"])
        self.assertEqual(mc.read_ledger(self.repo_path, PK["b"]), {cv: {"seen": T0, "vetoed": True}})
        self._git("update-ref", "-d", mc.PROPOSALS + c1)

        # at 3, one proposer and the witness are two seals: the gate refuses, as a row of the report
        T2, tip = T0 + 10 * W, repo.ref_commit("minds")
        c2 = propose(4, "m")
        self.assertEqual(cosign(T2), ["WAITING"])
        try:
            (row,) = mc.cosign(self.repo_path, SK["b"], now=T2 + W)
        except V.VarsError as e:
            self.fail(f"the gate's refusal is a row of the report, not a stop: {e}")
        self.assertEqual((row["proposal"], row["outcome"]), (c2, "REFUSED"))
        self.assertRegex(row["why"], r"\Athe gate: .*admission quorum")
        self.assertEqual(repo.ref_commit("minds"), tip)

        # withdrawn (its ref gone, no veto): it leaves the ledger, and made again it waits a whole window again
        self._git("update-ref", "-d", mc.PROPOSALS + c2)
        self.assertEqual(cosign(T2 + W + 1), [])
        self.assertNotIn(c2, mc.read_ledger(self.repo_path, PK["b"]))
        self.assertEqual(propose(4, "m", "a"), c2)
        U = T2 + W + 10
        self.assertEqual(cosign(U), ["WAITING"])
        self.assertEqual(cosign(U + W), ["COSIGNED"])
        self.assertEqual(mc.thresholds(repo), (4, 4))

        # the workflow cosigns after it witnesses, and pushes the ledger with the chain, in one atomic push
        flow = (ROOT_DIR / ".github" / "workflows" / "witness.yml").read_text()
        steps = [flow.find('python tools/minds_chain.py witness --key "$key"'),
                 flow.find('python tools/minds_chain.py cosign --key "$key" || outcome=$?'), flow.find('rm -f "$key"')]
        self.assertTrue(0 < steps[0] < steps[1] < steps[2], steps)
        self.assertIn('ledger=$(python tools/minds_chain.py cosign-ref --key "$key")', flow)
        self.assertIn('for ref in "$memory" "$ledger"; do', flow)

    def test_139_cosign_seals_only_a_raise_of_the_threshold_as_the_command_builds_it(self) -> None:
        """What the witness cosigns is rebuilt from the governing scope now and must be the proposed cell to the byte: a
        raise of the threshold of the roster as it is, up to a majority. A join or a lower threshold is refused, since its
        second seal would let one member pass the threshold alone (a second key of its own, or a threshold of 1; the
        analysis session on PR #95). Another member must have sealed it. Every other proposal is refused at first sight and
        moves nothing. The commands propose a threshold (not a join), name the ledger's ref and cosign."""
        mc = self._minds_chain()
        repo = self._cosign_chain(mc)  # m, a, b (the witness), p: four, at 2; a majority is 3
        T, tip = 1_800_000_000, repo.ref_commit("minds")
        keys = mc.roster(repo)

        def propose(keys_, admission, acceptance, say, sealers=("m",), name=None, seals=None):
            atoms, cell, s = mc._rotation(repo, list(keys_), admission, acceptance, say)
            seals = [V.Seal.sign(SK[k], cell.id, s) for k in sealers] if seals is None else seals(cell, s)
            c = repo.build_candidate_commit("minds", atoms, [cell], seals, parent_commit=tip)
            ref = mc.PROPOSALS + (name or cell.id.hex())
            self._git("update-ref", ref, c)
            return ref

        def why(ref: str) -> str:
            """The one row, refused at first sight; the chain does not move."""
            (row,) = mc.cosign(self.repo_path, SK["b"], now=T)
            self._git("update-ref", "-d", ref)
            self.assertEqual(repo.ref_commit("minds"), tip)
            self.assertEqual(row["outcome"], "REFUSED", row)
            return row["why"]

        raise3 = (keys, 3, 3, "admission and acceptance 3 of 4")
        # what loosens is refused: one member joins a second key of its own, or lowers the threshold to 1
        self.assertIn("a join or any change of the roster", why(propose([*keys, PK["c"]], 2, 2, "c joins")))
        self.assertIn("1 does not raise it", why(propose(keys, 1, 1, "admission and acceptance 1 of 4")))
        self.assertIn("a join or any change of the roster", why(propose([PK["m"], PK["a"], PK["b"]], 2, 2, "p leaves")))
        # above a majority, one member who stops answering would stop every rotation
        self.assertIn("a majority of the roster at most, 3 of 4", why(propose(keys, 4, 4, "admission and acceptance 4 of 4")))
        # not what `threshold` builds from the scope now
        self.assertIn("not the raise it reads as", why(propose(keys, 3, 4, "admission and acceptance 3 of 4")))
        self.assertIn("has this threshold already", why(propose(keys, 2, 2, "admission and acceptance 2 of 4")))
        # no other member's seal: the witness's own, a key off the roster; a bad signature does not read at all
        self.assertIn("no other member", why(propose(*raise3, sealers=("b",))))
        self.assertIn("no other member", why(propose(*raise3, sealers=("c",))))
        self.assertIn("signature on SEAL", why(propose(*raise3, seals=lambda cell, s: [
            V.Seal(h_target=cell.id, h_scope_ctx=s, actor_pubkey=PK["m"], signature=bytes(64))])))
        # not a scope cell, not named by a cell id, not a commit
        at: dict = {}
        put = lambda raw: mc._put(at, raw)  # noqa: E731
        decision = V.Cell(V.H_SCHEMA["decision"], put(V.atom_utf8("minds/x")), put(V.atom_utf8("not a rotation")),
                          slots=(put(V.atom_utf8("provisional")), V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))
        ref = mc.PROPOSALS + decision.id.hex()
        self._git("update-ref", ref, repo.build_candidate_commit("minds", at, [decision], [], parent_commit=tip))
        self.assertIn("holds no scope cell", why(ref))
        right = propose(*raise3, name="x")
        self.assertEqual(mc.cosign(self.repo_path, SK["b"], now=T)[0]["proposal"], "x")
        self.assertIn("not named by a scope cell id", why(right))
        cell_id = mc._rotation(repo, *raise3)[1].id.hex()
        self.assertIn("not named by a scope cell id", why(propose(*raise3, name=cell_id.upper())))
        blob = self._git("hash-object", "-w", "--stdin", stdin="not a commit")
        self._git("update-ref", mc.PROPOSALS + "ab" * 32, blob)
        why(mc.PROPOSALS + "ab" * 32)

        # the commands: a threshold is proposed, a join is not; the ledger's ref; cosign
        files = {k: self.repo_path / f"{k}.seed" for k in ("m", "b")}
        for k, f in files.items():
            f.write_text(SK[k].hex())

        def main(*argv: str) -> object:
            """The command's exit code, or that it printed its usage: a refusal here fails on the assertion."""
            try:
                return mc._main(list(argv))
            except SystemExit:
                return "usage"
            except V.VarsError as e:
                return str(e)

        with unittest.mock.patch.object(mc, "ROOT", self.repo_path), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(main("join", PK["c"].hex(), "c", "--key", str(files["m"]), "--propose"), "usage")
            self.assertEqual(main("threshold", "3", "--key", str(files["m"]), "--propose"), 0)
            self.assertEqual(main("cosign-ref", "--key", str(files["b"])), 0)
            self.assertEqual(main("cosign", "--key", str(files["b"])), 0)
        text = out.getvalue()
        self.assertIn(mc.cosign_ref(PK["b"]) + "\n", text)
        (row,) = json.loads(text[text.index("["):])
        self.assertEqual((row["proposal"], row["outcome"]), (cell_id, "WAITING"))
        self.assertEqual(repo.ref_commit("minds"), tip)

        # made stale by a rotation filed since: it supersedes a scope that no longer governs
        mc.join(self.repo_path, [SK["m"], SK["a"]], PK["c"], "c")
        (row,) = mc.cosign(self.repo_path, SK["b"], now=T + mc.COSIGN_WINDOW)
        self.assertEqual(row["outcome"], "REFUSED")
        self.assertIn("a join or any change of the roster", row["why"])

    def test_140_a_release_whose_checks_cannot_be_rerun_is_answered_by_neither_verdict(self) -> None:
        """verify-release answers what a release claims, rerun at its commit. Releases of 2026-10-19 before a512f8b read
        ../sigma-glyph as it happened to be, pinned by neither their statement nor a requirements.txt, so a member cannot
        rerun their checks: it records neither ATTESTED nor INVALID (UNREPRODUCIBLE, decided before any check runs). That
        is history: a commit outside it is answered by its checks whatever its files say, so a comment or an unused file
        naming a sibling cannot turn a failing check into no verdict (Codex, finding 3da1bc22 on #96). A claimed check
        this verifier does not run is the same. A claimed check that runs and fails is INVALID, pinned or not, and a
        check the release never claimed is no part of the answer."""
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        mc.join(self.repo_path, SK["m"], PK["b"], "b")
        repo = V.GitVarsRepo(self.repo_path)

        def git(*args: str, stdin: str = "", env=None) -> str:
            return subprocess.run(["git", "-C", str(self.repo_path), *args], input=stdin, capture_output=True, text=True,
                                  check=True, env=env).stdout.strip()

        def commit(salt: str, files: dict, *parents: str) -> str:
            """A commit holding `files` (path: text), on no branch."""
            index = Path(tempfile.mkdtemp())
            self.addCleanup(shutil.rmtree, index, True)
            env = dict(os.environ, GIT_INDEX_FILE=str(index / "index"))
            for path, text in {**files, "salt": salt}.items():
                oid = git("hash-object", "-w", "--stdin", stdin=text)
                git("update-index", "--add", "--cacheinfo", f"100644,{oid},{path}", env=env)
            return git("commit-tree", git("write-tree", env=env), *(x for p in parents for x in ("-p", p)), "-m", salt)

        old = {"proofs/lakefile.toml": 'srcDir = "../../sigma-glyph/proofs"\n',
               "test_vars1.py": 'import sys\nvectors = PROJECTS_DIR / "primitives" / "vectors"\n'}
        ran: list = []

        def answer(sha: str, claimed: list, lines: list, **release) -> tuple:
            """A member's answer to a release of `sha` claiming `claimed`, its checks giving `lines`: the verdict and the
            lines it rests on, why it cannot be rerun, or why the statement is refused. Never a crash, so a mutant fails
            here on the assertion."""
            _, r = mc.release(self.repo_path, SK["m"], sha, claimed, **release)
            tip = repo.ref_commit("minds")

            def checks(repo_dir, sha_, rules, siblings=None, chain=None):
                ran.append(sha_)
                return list(lines), all(x.endswith(" OK") for x in lines)
            try:
                _, ok, got = mc.verify_release(self.repo_path, SK["b"], r["decision"], "bob", checks=checks)
            except mc.Unreproducible as e:
                self.assertEqual(repo.ref_commit("minds"), tip)
                return "UNREPRODUCIBLE", str(e)
            except V.VarsError as e:
                return "REFUSED", str(e)
            return ("ATTESTED" if ok else "INVALID"), got

        # the history before the first requirements.txt: its commits read the siblings beside the checkout
        early = commit("0", {"test_vars1.py": "import sys\n"})
        unpinned = commit("1", old, early)
        pinned = commit("3", old, unpinned)
        # that history is this repository's, checked where the checkout holds it (a shallow clone, as CI's, does not): no
        # commit up to UNPINNED_UNTIL carries a requirements.txt, and every commit since does
        here = ["git", "-C", str(ROOT_DIR)]
        if subprocess.run([*here, "cat-file", "-e", f"{mc.UNPINNED_UNTIL}^{{commit}}"], capture_output=True).returncode == 0:
            def without(*rev: str) -> tuple:
                revs = subprocess.run([*here, "rev-list", *rev], capture_output=True, text=True, check=True).stdout.split()
                out = subprocess.run([*here, "cat-file", "--batch-check"], capture_output=True, text=True, check=True,
                                     input="".join(f"{r}:requirements.txt\n" for r in revs)).stdout.splitlines()
                return len(revs), sum(line.endswith(" missing") for line in out)
            self.assertEqual(without(mc.UNPINNED_UNTIL)[0], without(mc.UNPINNED_UNTIL)[1])
            self.assertEqual(without("HEAD", f"^{mc.UNPINNED_UNTIL}")[1], 0)
        unittest.mock.patch.object(mc, "UNPINNED_UNTIL", pinned).start()
        self.addCleanup(unittest.mock.patch.stopall)
        # read from a sibling nothing pins: neither verdict, and no check is run
        verdict, why = answer(unpinned, ["x OK"], ["x OK"])
        self.assertEqual(verdict, "UNREPRODUCIBLE")
        self.assertIn("sigma-glyph (read by proofs/lakefile.toml:1), primitives (read by test_vars1.py:2)", why)
        self.assertEqual(ran, [])
        # pinned by the statement: a failing check is a failure; a commit of that history that reads no sibling, answered
        pins = {"sigma-glyph": "1" * 40, "primitives": "2" * 40}
        self.assertEqual(answer(pinned, ["x OK"], ["x FAILED"], siblings=pins), ("INVALID", ["x FAILED"]))
        self.assertEqual(answer(early, ["x OK"], ["x OK"]), ("ATTESTED", ["x OK"]))
        # outside that history the checks answer, whatever the files name: by its requirements.txt, by the same reads,
        # by a comment in a file nothing reads (Codex's F1); a commit that reads no sibling needs no pin
        self.assertEqual(answer(commit("2", {**old, "requirements.txt": "sigma-glyph==1.0.1\n"}), ["x OK"], ["x FAILED"]),
                         ("INVALID", ["x FAILED"]))
        comment = {"test_vars1.py": "import sys\n", "unused.toml": "# historical path: ../sigma-glyph/proofs\n"}
        self.assertEqual(answer(commit("2b", comment), ["x OK"], ["x FAILED"]), ("INVALID", ["x FAILED"]))
        self.assertEqual(answer(commit("2c", comment), ["x OK"], ["x OK"]), ("ATTESTED", ["x OK"]))
        self.assertEqual(answer(commit("2a", old), ["x OK"], ["x FAILED"]), ("INVALID", ["x FAILED"]))
        self.assertEqual(answer(commit("4", {"test_vars1.py": "import sys\n"}), ["x OK"], ["x OK"]), ("ATTESTED", ["x OK"]))
        self.assertEqual(len(ran), 7)

        # what the statement claims is answered: an unclaimed check that passes is no part of it, and one that fails earns
        # no seal (leaving it out cannot be told from a commit that did not have it); a claim that fails is INVALID first
        fresh = lambda salt: commit(salt, {"requirements.txt": "sigma-glyph==1.0.1\n"})  # noqa: E731
        self.assertEqual(answer(fresh("5a"), ["x OK", "y OK"], ["x OK", "z OK", "y OK"]), ("ATTESTED", ["x OK", "y OK"]))
        verdict, why = answer(fresh("5"), ["x OK", "y OK"], ["x OK", "z FAILED", "y OK"])
        self.assertEqual(verdict, "UNREPRODUCIBLE")
        self.assertIn("runs ['z'] at main@", why)
        self.assertEqual(answer(fresh("6"), ["x OK", "y OK"], ["x OK", "y FAILED"]), ("INVALID", ["x OK", "y FAILED"]))
        self.assertEqual(answer(fresh("6a"), ["x OK", "y OK"], ["x FAILED"]), ("INVALID", ["x FAILED"]))
        self.assertEqual(answer(fresh("6b"), ["x OK"], ["x FAILED", "z FAILED"]), ("INVALID", ["x FAILED"]))
        verdict, why = answer(fresh("7"), ["x OK", "y OK"], ["x OK"])
        self.assertEqual(verdict, "UNREPRODUCIBLE")
        self.assertIn("claims ['y'], which this verifier does not run", why)
        # the profile stays out of the checks and is checked as before
        self.assertEqual(answer(fresh("8"), ["x OK"], ["x OK"], profile="0" * 64),
                         ("INVALID", ["x OK", "release profile 000000000000 is the commit's FAILED"]))

        # the witness reports it and records nothing; the command says so with its own exit code
        tip = repo.ref_commit("minds")
        try:
            done = mc.witness(self.repo_path, SK["b"], "bob", checks=lambda *a, **kw: (["x OK"], True))
        except V.VarsError as e:
            self.fail(f"an unreproducible release is a row of the witness's report, not a stop: {e}")
        self.assertEqual({(x["verdict"], x["commit"]) for x in done}, {("UNREPRODUCIBLE", None)})
        self.assertEqual(len(done), 3)
        self.assertEqual(repo.ref_commit("minds"), tip)
        key = self.repo_path / "b.seed"
        key.write_text(SK["b"].hex())
        with unittest.mock.patch.object(mc, "ROOT", self.repo_path), contextlib.redirect_stdout(io.StringIO()) as out:
            code = mc._main(["verify-release", next(x["decision"] for x in done if "sigma-glyph" in x["why"]), "--key",
                             str(key), "--name", "bob"])
        self.assertEqual((code, json.loads(out.getvalue())["verdict"]), (3, "UNREPRODUCIBLE"))

        # a statement that claims no checks, or one that did not pass, is no release to verify
        head = f"minds release main@{'a' * 40} rules@{'b' * 64};"
        for statement in (head, head + " checks:", head + f" checks: ; profile@{'0' * 64}"):
            with self.assertRaisesRegex(V.VarsError, "names no checks"):
                mc.claimed_checks(statement)
        self.assertEqual(mc.claimed_checks(head + f" checks: x OK; y OK; profile@{'0' * 64}"), ["x", "y"])
        self.assertIn("did not pass", answer(fresh("10"), ["x FAILED"], ["x FAILED"])[1])

    def test_142_the_witness_signs_lines_a_keyless_job_ran(self) -> None:
        """The witness in two jobs (.github/workflows/witness.yml): `precheck`, holding only the public key, runs the
        checks of every release waiting for it that it has not answered and writes their lines; `witness` with
        `recorded` in place of the checks verifies each release from those lines alone and runs nothing. The verdicts
        are those of one job running both. A release the verify job did not run is UNCHECKED and records nothing; a
        document for another key, or a malformed one, is refused."""
        mc = self._minds_chain()
        sk, skw = b"\x07" * 32, b"\x0a" * 32
        pkw = V.ed25519_pubkey(skw)
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, pkw, "github-actions")
        _, r1 = mc.release(self.repo_path, sk, "b" * 40, ["test_vars1 OK"])
        _, r2 = mc.release(self.repo_path, sk, "c" * 40, ["test_vars1 OK"])
        ran = []

        def checks(repo_dir, sha, rules, **kw):
            ran.append(sha)
            return (["test_vars1 OK"], True) if sha == "b" * 40 else (["test_vars1 FAILED"], False)
        doc = mc.precheck(self.repo_path, pkw, checks=checks)
        self.assertEqual([(r["decision"], r["ok"]) for r in doc["runs"]],
                         [(r1["decision"].hex(), True), (r2["decision"].hex(), False)])
        self.assertEqual(mc.awaiting(self.repo_path, pkw), [r1["decision"], r2["decision"]], "precheck records nothing")
        with self.assertRaises(V.VarsError):
            mc.recorded(doc, V.ed25519_pubkey(sk))
        with self.assertRaises(V.VarsError):
            mc.recorded(dict(doc, runs=[{"inputs": "x", "lines": "test_vars1 OK", "ok": True}]), pkw)
        _, r3 = mc.release(self.repo_path, sk, "d" * 40, ["test_vars1 OK"])  # recorded after the verify job read
        done = mc.witness(self.repo_path, skw, "github-actions", checks=mc.recorded(json.loads(json.dumps(doc)), pkw))
        self.assertEqual([(x["decision"], x["verdict"]) for x in done],
                         [(r1["decision"].hex(), "ATTESTED"), (r2["decision"].hex(), "INVALID"),
                          (r3["decision"].hex(), "UNCHECKED")])
        self.assertEqual(ran, ["b" * 40, "c" * 40], "the sign job ran no check")
        self.assertEqual(mc.awaiting(self.repo_path, pkw), [r3["decision"]], "the unchecked release still waits")
        lens = V.GitVarsRepo(self.repo_path).lens("minds")
        self.assertTrue(lens["settled"][r1["decision"]])
        self.assertFalse(lens["settled"][r2["decision"]])

    def test_143_next_offers_no_act_on_a_release_no_one_can_verify(self) -> None:
        """`next` and `status` on a release whose checks no member can rerun (`release_inputs` raises Unreproducible: the three
        releases of 2026-10-19): it waits for ever, so `next` says so instead of naming whom it waits for, and offers
        no attest of it and no cosign of a verdict that counts only for it. A release anyone can verify keeps both."""
        from unittest import mock
        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        mc.join(self.repo_path, SK["m"], PK["b"], "b")
        mc.join(self.repo_path, SK["m"], PK["c"], "c")
        mc.set_threshold(self.repo_path, SK["m"], 2)
        _, old = mc.release(self.repo_path, SK["m"], "b" * 40, ["test_vars1 OK"])
        _, new = mc.release(self.repo_path, SK["m"], "c" * 40, ["test_vars1 OK"])
        real = mc.unpinned_reads
        with mock.patch.object(mc, "unpinned_reads",
                               lambda repo_dir, sha, pins: ["sigma-glyph (read by x:1)"] if sha == "b" * 40 else real(repo_dir, sha, pins)):
            doc = mc.next_acts(self.repo_path)
            text = mc.next_text(doc)
            st = mc.status(self.repo_path)
        rows = {r["id"]: r for r in st["releases"]}
        self.assertEqual((st["unverifiable"], "unreproducible" in rows[new["decision"].hex()]),
                         ([rows[old["decision"].hex()]["name"]], False), "status names the same release as next does")
        vars_dir = self.repo_path / ".git" / "vars"
        vars_dir.mkdir(parents=True, exist_ok=True)
        (vars_dir / "maintainer.key").write_text(SK["m"].hex())
        one = mc.status(self.repo_path)["admission"]
        (vars_dir / "b.key").write_text(SK["b"].hex())
        two = mc.status(self.repo_path)["admission"]
        self.assertEqual([(x["keys_on_this_host"], x["this_host_is_the_quorum"]) for x in (one, two)], [(1, False), (2, True)],
                         "status says when the seeds of a threshold's worth of keys sit on this host")
        wait = {w["cell"]: w for w in doc["waiting"]}
        acts = {(r["act"], r["cell"]) for r in doc["acts"]}
        on = lambda d: {a for a, c in acts if c == d["decision"].hex()}  # noqa: E731
        self.assertIn("unreproducible", wait.get(old["decision"].hex(), {}), doc["waiting"])
        self.assertNotIn("unreproducible", wait.get(new["decision"].hex(), {}), doc["waiting"])
        self.assertEqual(on(old), set(), "no act on the release no one can verify")
        self.assertIn("attest", on(new), "an attest of the release anyone can verify")
        self.assertIn("cannot be verified by anyone", text)
        cos = [r for r in doc["acts"] if r["act"] == "cosign"
               and any(f["cell"] == old["decision"].hex() for f in r["flips"])]
        self.assertEqual(cos, [], "no cosign that settles it")

    def test_141_mutant_workers_mutate_trees_of_their_own_that_are_the_working_tree(self) -> None:
        """tools/run_mutants.py runs N mutants at once, each in a worker's own clone: the working tree as it is (HEAD,
        its uncommitted changes and new files, the chain's refs, the built Lean executables by a link; not what git
        ignores), so a mutant is applied, built and tested there alone. Pooled or sharded, the verdicts are the serial
        run's, and no worker touches the checkout it was started from: a link is copied as a link and nothing is written
        through one (Codex, finding 1e86277d on #98)."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("run_mutants", ROOT_DIR / "tools" / "run_mutants.py")
        rm = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(rm)
        fx = Path(self.tmp.name) / "fixture"
        fx.mkdir()
        g = lambda *a: subprocess.run(["git", "-C", str(fx), *a], capture_output=True, check=True).stdout.decode().strip()
        g("init", "-q")
        files = {".gitignore": "ignored.txt\n", "subject.py": "value = 1\nother = 3\n", "gone.py": "x = 0\n",
                 "kept.py": "y = 0\n", "mutants.json": json.dumps({
                     "m-a": {"file": "subject.py", "find": "value = 1", "replace": "value = 2", "kills": ["sx.T.test_value"]},
                     "m-b": {"file": "subject.py", "find": "other = 3", "replace": "other = 4", "kills": ["sx.T.test_value"]}}),
                 "sx.py": "import os, unittest\nfrom pathlib import Path\nfrom subject import value\n"
                          "class T(unittest.TestCase):\n    def test_value(self):\n"
                          "        with open(os.environ['MINDS_TEST_LOG'], 'a') as f:\n"
                          "            f.write(str(Path(__file__).resolve().parent) + '\\n')\n"
                          "        self.assertEqual(value, 1)\n"
                          "        self.assertEqual(Path('old.txt').read_text(), 'original\\n')\n"
                          "        self.assertEqual(Path('selected.txt').read_text(), 'replacement\\n')\n",
                 "old.txt": "original\n", "new.txt": "replacement\n"}
        for name, text in files.items():
            (fx / name).write_text(text)
        # tracked links: one relative, one naming this checkout's own file by its absolute path
        (fx / "selected.txt").symlink_to("old.txt")
        (fx / "abs.txt").symlink_to(fx / "old.txt")
        g("add", "-A")
        g("commit", "-q", "-m", "fixture")
        g("update-ref", "refs/vars/heads/minds", g("rev-parse", "HEAD"))
        # the working tree's own state: a change, a new file, a deletion, an ignored file and the built executables
        (fx / "kept.py").write_text("y = 1\n")
        (fx / "new.py").write_text("z = 0\n")
        (fx / "gone.py").unlink()
        (fx / "ignored.txt").write_text("not the tree\n")
        (fx / "selected.txt").unlink()
        (fx / "selected.txt").symlink_to("new.txt")  # the link now names another file
        (fx / "abs.txt").unlink()
        (fx / "abs.txt").write_text("local\n")  # the link is now a file
        (fx / "proofs" / ".lake" / "build").mkdir(parents=True)
        (fx / "proofs" / ".lake" / "build" / "exe").write_text("built\n")

        def tree_files(root: Path) -> dict:
            return {str(f.relative_to(root)): f.read_bytes() for f in root.rglob("*")
                    if f.is_file() and ".git" not in f.relative_to(root).parts and "proofs" not in f.relative_to(root).parts}

        want = {k: v for k, v in tree_files(fx).items() if k != "ignored.txt"}
        with unittest.mock.patch.object(rm, "ROOT", fx):
            base = Path(self.tmp.name) / "workers"
            base.mkdir()
            try:
                trees = rm.worker_trees(2, base)
            finally:  # refusing a tree would be safe; writing into this checkout through a link never is
                self.assertEqual((fx / "old.txt").read_text(), "original\n", "nothing is written through a link")
            self.assertEqual(len(set(trees)), 2)
            for t in trees:
                self.assertEqual(tree_files(t), want, "a worker's tree is the working tree")
                link = t / "selected.txt"
                self.assertEqual((link.is_symlink() and os.readlink(link), (t / "old.txt").read_text()),
                                 ("new.txt", "original\n"), "a link is copied as a link")
                self.assertFalse((t / "abs.txt").is_symlink())
                self.assertEqual((t / "proofs" / ".lake").resolve(), (fx / "proofs" / ".lake").resolve())
                self.assertEqual(subprocess.run(["git", "-C", str(t), "rev-parse", "refs/vars/heads/minds"], capture_output=True,
                                                text=True).stdout.strip(), g("rev-parse", "refs/vars/heads/minds"))
            # a mutant is written into a file of the tree, never through a link (here into new.txt)
            self.assertEqual(rm.run("m-link", {"file": "selected.txt", "find": "replacement", "replace": "other",
                                               "kills": ["sx.T.test_value"]}, trees[0])[1][:30],
                             "selected.txt is a link or unde")
            (trees[0] / "subject.py").write_text("value = 9\n")
            self.assertEqual((trees[1] / "subject.py").read_text(), files["subject.py"], "each worker has its own files")
            self.assertEqual((fx / "subject.py").read_text(), files["subject.py"])

            log = Path(self.tmp.name) / "ran-in"

            def main(*argv: str) -> tuple:
                log.write_text("")
                with unittest.mock.patch.dict(os.environ, {"MINDS_TEST_LOG": str(log)}), \
                        contextlib.redirect_stdout(io.StringIO()) as out:
                    code = rm.main(list(argv))
                verdicts = sorted(line.split(":")[0] for line in out.getvalue().splitlines()
                                  if line.startswith(("killed", "SURVIVED")))
                return code, verdicts, sorted(log.read_text().split())

            serial = main("--jobs", "1")
            self.assertEqual(serial, (1, ["SURVIVED m-b", "SURVIVED m-b", "killed   m-a"], [str(fx.resolve())] * len(serial[2])))
            pooled = main("--jobs", "2")
            self.assertEqual(pooled[:2], serial[:2], "pooled, the serial verdicts")
            self.assertEqual((pooled[2].count(str(fx.resolve())), len(pooled[2])), (1, len(serial[2])),
                             f"no worker ran in the checkout: there each test is asked once, before any mutant: {pooled[2]}")
            self.assertEqual([main("--jobs", "2", "--shard", s)[:2] for s in ("1/2", "2/2")],
                             [(0, ["killed   m-a"]), (1, ["SURVIVED m-b", "SURVIVED m-b"])])
            # a test red without a mutant kills none, in a shard as by name: CI counted two so (Codex 8b6ac723 on #230)
            (fx / "new.txt").write_text("red\n")
            self.assertEqual([main("--jobs", "2", *a)[:2] for a in (("--shard", "1/2"), (), ("m-a",))], [(2, [])] * 3)
            (fx / "new.txt").write_text("replacement\n")
        self.assertEqual((fx / "subject.py").read_text(), files["subject.py"], "the runner restores the file")
        self.assertEqual(list((fx / ".git" / "mutant-workers").iterdir()), [], "the workers' clones are removed")
        # a kernel crate is built once, unmutated, before any worker starts (so they do not each install its toolchain
        # at once, CI run 43531374137); one that does not build stops the run with no verdict, rather than counting its
        # mutants as survivors
        (fx / "crate" / "src").mkdir(parents=True)
        (fx / "crate" / "Cargo.toml").write_text("this is not a manifest [\n")
        (fx / "crate" / "src" / "lib.rs").write_text("pub fn f() -> u32 { 1 }\n")
        doc = json.loads(files["mutants.json"])
        doc["m-c"] = {"file": "crate/src/lib.rs", "find": "{ 1 }", "replace": "{ 2 }", "kills": ["sx.T.test_value"]}
        (fx / "mutants.json").write_text(json.dumps(doc))
        with unittest.mock.patch.object(rm, "ROOT", fx), \
                unittest.mock.patch.object(rm, "KERNELS", {"fx": ("crate", (), "fx.wasm", "MINDS_FX_WASM", "crate/fx.wasm")}), \
                unittest.mock.patch.dict(os.environ, {"MINDS_KERNEL_TARGET": str(Path(self.tmp.name) / "targets")}):
            self.assertEqual(main("--jobs", "2"), (2, [], []), "nothing runs when a crate does not build unmutated")
            self.assertEqual(rm.baseline({"fx"})[0][:40], "fx: the unmutated crate does not build: ")

    def test_144_portable_frame_attestation_and_fraud_proof(self) -> None:
        """Obligation 55e769d6488c: ~12 KB portable frame attestations (`vars-1.frame-attestation@1` +
        `minds.revindex@1`) and one-object fraud proofs (`minds.revindex-fraud@1` / `judge_portable`),
        published beside the full bundle and verified identically in Python and JavaScript."""
        import importlib.util
        import verify.minds_verify as MV
        sys_ew = str(ROOT_DIR / "experiments" / "witness")
        if sys_ew not in sys.path:
            sys.path.insert(0, sys_ew)
        import frame as FR  # noqa: E402
        import revindex as RX  # noqa: E402
        ps_spec = importlib.util.spec_from_file_location("publish_site", ROOT_DIR / "tools" / "publish_site.py")
        PS = importlib.util.module_from_spec(ps_spec)
        ps_spec.loader.exec_module(PS)

        mc = self._minds_chain()
        mc.init(self.repo_path, SK["m"])
        mc.join(self.repo_path, SK["m"], PK["b"], "b")
        ok = lambda *a, **kw: (["test_vars1 OK"], True)
        _, rel = mc.release(self.repo_path, SK["m"], "a" * 40, ["test_vars1 OK"])
        did = rel["decision"]
        mc.verify_release(self.repo_path, SK["b"], did, "b", checks=ok)
        _, rel2 = mc.release(self.repo_path, SK["m"], "b" * 40, ["test_vars1 OK"])
        mc.verify_release(self.repo_path, SK["b"], rel2["decision"], "b", checks=ok)
        pid = rel2["projection"]

        repo = V.GitVarsRepo(self.repo_path)
        unsigned_frame = PS.build_frame_attestation(repo, mc.SCOPE, did, pid)
        full_att = V.export_attestation(repo, mc.SCOPE, did, pid)
        self.assertEqual(unsigned_frame["format"], MV.FRAME_ATTESTATION_FORMAT)
        frame_bytes = len(json.dumps(unsigned_frame, separators=(",", ":")).encode())
        full_bytes = len(json.dumps(full_att, separators=(",", ":")).encode())
        self.assertLess(frame_bytes, full_bytes)

        # Without a signed revindex root, verify_frame_attestation refuses `accepted` and reports `accepted_unless_refuted`.
        r_unsig = MV.verify_frame_attestation(unsigned_frame, require=[PK["m"], PK["b"]])
        self.assertTrue(r_unsig["accepted_unless_refuted"] and r_unsig["clean_cone"] and r_unsig["projection_witnessed"])
        self.assertFalse(r_unsig["root_signed"])
        self.assertFalse(r_unsig["accepted"])

        # Signing the revindex root binds (root, size, tip) to the trusted keys.
        rev_meta = unsigned_frame["revindex"]
        frame_att = PS.build_frame_attestation(
            repo, mc.SCOPE, did, pid,
            root_seals=[
                MV.sign_revindex_root(SK["m"], rev_meta["root"], rev_meta["size"], unsigned_frame["tip"]),
                MV.sign_revindex_root(SK["b"], rev_meta["root"], rev_meta["size"], unsigned_frame["tip"]),
            ],
        )
        r_ok = MV.verify_frame_attestation(frame_att, require=[PK["m"], PK["b"]])
        self.assertTrue(r_ok["accepted"] and r_ok["root_signed"] and r_ok["accepted_unless_refuted"])
        r_miss = MV.verify_frame_attestation(frame_att, require=[PK["m"], PK["c"]])
        self.assertFalse(r_miss["accepted"])
        self.assertIn(PK["c"].hex(), r_miss["required_missing"])

        # Tampered root seal signature must be refused.
        bad_sig = json.loads(json.dumps(frame_att))
        s0 = bad_sig["root_seals"][0]["sig"]
        bad_sig["root_seals"][0]["sig"] = ("00" if not s0.startswith("00") else "01") + s0[2:]
        with self.assertRaises(MV.VarsError):
            MV.verify_frame_attestation(bad_sig, require=[PK["m"]])

        # Tampered Merkle leaf path must be refused.
        bad_leaf = json.loads(json.dumps(frame_att))
        p0 = bad_leaf["revindex"]["leaves"][0]["path"][0]
        bad_leaf["revindex"]["leaves"][0]["path"][0] = ("00" if not p0.startswith("00") else "01") + p0[2:]
        with self.assertRaises(MV.VarsError):
            MV.verify_frame_attestation(bad_leaf, require=[PK["m"]])

        # Unchained rogue scope cell appended to `scopes` must be refused.
        bad_scope = json.loads(json.dumps(frame_att))
        bad_scope["scopes"].append(bad_scope["scopes"][0])
        with self.assertRaises(MV.VarsError):
            MV.verify_frame_attestation(bad_scope, require=[PK["m"]])

        # Portable fraud proof: omitted verdict & fabricated edge in a lying revindex tree.
        T = FR.Tip(V, repo, mc.SCOPE)
        real_entries = RX.reverse(T)
        liar_omit = {k: {kk: list(vv) for kk, vv in ent.items()} for k, ent in real_entries.items()}
        liar_omit[did]["payload"] = []
        ix_omit = RX.Index(T, liar_omit)
        fraud_omit = PS.build_portable_fraud(T, ix_omit, RX.refute(T, ix_omit.leaf(did)))
        self.assertTrue(MV.judge_portable(fraud_omit)["refuted"])

        liar_list = {k: {kk: list(vv) for kk, vv in ent.items()} for k, ent in real_entries.items()}
        fake_seal = next(iter(T.seals))
        liar_list[did]["invalidates"] = [fake_seal]
        ix_list = RX.Index(T, liar_list)
        fraud_list = PS.build_portable_fraud(T, ix_list, RX.refute(T, ix_list.leaf(did)))
        self.assertTrue(MV.judge_portable(fraud_list)["refuted"])

        bad_fraud = json.loads(json.dumps(fraud_omit))
        bad_fraud["root"] = "ff" * 32
        self.assertFalse(MV.judge_portable(bad_fraud)["refuted"])

        # Red tests (claude review on PR #152): a host builds a lying revindex omitting (1) an eviction or
        # (2) a withdrawal verdict at a witnessed tip; verify-frame must fail (exit != 0, no `accepted`) while
        # judge-fraud passes (exit 0).
        def build_witnessed_liar_case(scope_name: str, omit_withdrawal: bool):
            ch = self._small(scope=scope_name, members=("a", "b"), adm=1, acc=1)
            at: dict[bytes, bytes] = {}
            pol = ch.policy(at, 1, ["a", "b"])
            d_cell = ch.decision("d", at, pol)
            ch.commit(at, [d_cell], [("a", d_cell)])
            at = {}
            va = ch.verdict("va", at, d_cell.id, V.H_ATTESTED, "a-v")
            ch.commit(at, [va], [("a", va)])
            at = {}
            if omit_withdrawal:
                liar_cell = ch.verdict("wx", at, d_cell.id, V.H_VERDICT_INVALID, "a-v")
                ch.commit(at, [liar_cell], [("a", liar_cell)])
            else:
                liar_cell = V.Cell(V.H_SCHEMA["axiom"], ch.put(at, V.atom_utf8(f"{scope_name}/ev")),
                                   ch.put(at, V.atom_utf8("evict")),
                                   h_invalidates=ch.put(at, V.atom_hvec([d_cell.id])))
                ch.commit(at, [liar_cell], [("a", liar_cell)])
            tip_liar = ch.tip
            h_in, h_state = repo.projection_digests(scope_name, tip_liar)
            at_p: dict[bytes, bytes] = {}
            pr_cell = V.Cell(V.H_SCHEMA["projection"], ch.put(at_p, V.atom_utf8(f"{scope_name}/proj")),
                             V.H_EMPTY, slots=(ch.put(at_p, V.atom_utf8(tip_liar)), ch.s.slots[2], h_in, h_state, pol))
            ch.commit(at_p, [pr_cell], [("a", pr_cell), ("b", pr_cell)])
            T_l = FR.Tip(V, repo, scope_name, tip_liar)
            entries_l = RX.reverse(T_l)
            liar_ent = {k: {kk: list(vv) for kk, vv in ent.items()} for k, ent in entries_l.items()}
            if omit_withdrawal:
                liar_ent[d_cell.id]["payload"] = [x for x in liar_ent[d_cell.id]["payload"] if x != liar_cell.id]
                liar_ent[d_cell.id]["attests"] = [x for x in liar_ent[d_cell.id]["attests"] if x != liar_cell.id]
            else:
                liar_ent[d_cell.id]["invalidates"] = []
            ix_l = RX.Index(T_l, liar_ent)
            fr_l = FR.frame(T_l, d_cell.id)
            if omit_withdrawal:
                for fk in ("judges", "guard", "watch", "evaluated"):
                    fr_l[fk] = [x for x in fr_l[fk] if x != liar_cell.id]
            part_l = RX.closed_part(T_l, ix_l, fr_l)
            part_l["format"] = MV.REVINDEX_FORMAT
            base_frame = PS.build_frame_attestation(repo, scope_name, d_cell.id, pr_cell.id, tip=tip_liar)
            base_frame["revindex"] = part_l
            base_frame["root_seals"] = []
            fraud_l = PS.build_portable_fraud(T_l, ix_l, RX.refute(T_l, ix_l.leaf(d_cell.id)))
            return base_frame, fraud_l

        ev_frame, ev_fraud = build_witnessed_liar_case("red-evict", omit_withdrawal=False)
        wd_frame, wd_fraud = build_witnessed_liar_case("red-withdraw", omit_withdrawal=True)

        # CLI verbs recorded as shared vectors against minds_verify.mjs (basenames inside cwd).
        td = Path(self.tmp.name) / "cli_frame"
        td.mkdir()
        (td / "frame.json").write_text(json.dumps(frame_att))
        (td / "uframe.json").write_text(json.dumps(unsigned_frame))
        (td / "badsig.json").write_text(json.dumps(bad_sig))
        (td / "badleaf.json").write_text(json.dumps(bad_leaf))
        (td / "fraud.json").write_text(json.dumps(fraud_omit))
        (td / "badfraud.json").write_text(json.dumps(bad_fraud))
        (td / "evframe.json").write_text(json.dumps(ev_frame))
        (td / "evfraud.json").write_text(json.dumps(ev_fraud))
        (td / "wdframe.json").write_text(json.dumps(wd_frame))
        (td / "wdfraud.json").write_text(json.dumps(wd_fraud))
        cli = lambda *argv: subprocess.run(
            [sys.executable, str(ROOT_DIR / "verify" / "minds_verify.py"), *argv],
            cwd=td, capture_output=True, text=True,
        )
        c1 = cli("verify-frame", "frame.json", "--require", PK["m"].hex(), "--require", PK["b"].hex())
        self.assertEqual(c1.returncode, 0, c1.stderr)
        self.assertTrue(json.loads(c1.stdout)["accepted"])
        c2 = cli("inspect-frame", "frame.json")
        self.assertEqual(c2.returncode, 0, c2.stderr)
        self.assertTrue(json.loads(c2.stdout)["accepted_under_own_policy"])
        cu = cli("verify-frame", "uframe.json", "--require", PK["m"].hex(), "--require", PK["b"].hex())
        self.assertEqual(cu.returncode, 1, cu.stderr)
        cu_out = json.loads(cu.stdout)
        self.assertNotIn("accepted", cu_out)
        self.assertTrue(cu_out["accepted_unless_refuted"])
        self.assertFalse(cu_out["root_signed"])
        c_iu = cli("inspect-frame", "uframe.json")
        self.assertEqual(c_iu.returncode, 1)
        self.assertFalse(json.loads(c_iu.stdout)["accepted_under_own_policy"])
        c3 = cli("verify-frame", "frame.json", "--require", PK["c"].hex())
        self.assertEqual(c3.returncode, 1)
        c_bs = cli("verify-frame", "badsig.json", "--require", PK["m"].hex())
        self.assertEqual(c_bs.returncode, 2)
        c4 = cli("verify-frame", "badleaf.json", "--require", PK["m"].hex())
        self.assertEqual(c4.returncode, 2)
        c5 = cli("judge-fraud", "fraud.json")
        self.assertEqual(c5.returncode, 0, c5.stderr)
        c6 = cli("judge-fraud", "badfraud.json")
        self.assertEqual(c6.returncode, 1, c6.stderr)

        for ff, fr in (("evframe.json", "evfraud.json"), ("wdframe.json", "wdfraud.json")):
            cf = cli("verify-frame", ff, "--require", PK["a"].hex())
            self.assertEqual(cf.returncode, 1, cf.stderr)
            cf_out = json.loads(cf.stdout)
            self.assertNotIn("accepted", cf_out)
            self.assertFalse(cf_out["root_signed"])
            cj = cli("judge-fraud", fr)
            self.assertEqual(cj.returncode, 0, cj.stderr)
            self.assertTrue(json.loads(cj.stdout)["refuted"])

        # Live chain publish_site smoke check: emits verified frame-<did>.json beside attestation-<did>.json.
        site_dir = Path(self.tmp.name) / "site_out"
        site_dir.mkdir()
        with unittest.mock.patch.object(PS, "ROOT", ROOT_DIR):
            idx = PS.publish(site_dir)
        self.assertIn("frame_attestation", idx)
        self.assertTrue((site_dir / idx["frame_attestation"]["file"]).is_file())
        self.assertLess(idx["frame_attestation"]["bytes"], (site_dir / idx["attestation"]["file"]).stat().st_size)

    def test_151_a_frame_accepts_only_what_the_full_bundle_accepts(self) -> None:
        """A frame says yes only where `verify_attestation` does: not over an evicted ground, an unsettled ground, a scope
        cell its maker chose, a withdrawal its maker hid by a shorter list of scopes, an endorsement resting on the decision
        itself, or cells of another scope. Both are of the projection's tip; what came after it only the bundle shows."""
        import importlib.util
        import minds_verify as MV  # the module the vector recorder listens to (tools/verify_vectors.py)
        spec = importlib.util.spec_from_file_location("publish_site", ROOT_DIR / "tools" / "publish_site.py")
        PS = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(PS)

        def start(name, relies=lambda ch: [], thr=2, own=True, who=("a", "b")):
            ch = self._small(name, members=("a", "b"))
            grounds = relies(ch)
            at: dict[bytes, bytes] = {}
            d = ch.decision("d", at, ch.policy(at, thr, ["a", "b"]) if own else V.H_EMPTY, relies=grounds)
            ch.commit(at, [d], [("a", d)])
            for k in who:
                at = {}
                v = ch.verdict("v" + k, at, d.id, V.H_ATTESTED, k + "-v")
                ch.commit(at, [v], [(k, v)])
            return ch, d

        def ground(ch, judged=False):
            at: dict[bytes, bytes] = {}
            x = ch.decision("x", at, ch.policy(at, 2, ["a", "b"])) if judged else ch.axiom("x", at)
            ch.commit(at, [x], [("a", x)])
            return [x.id]

        def rotate(ch):
            at: dict[bytes, bytes] = {}
            old, keys = ch.s, ch.put(at, V.atom_hvec(sorted(PK[m] for m in "ab")))
            pol = ch.put(at, V.atom_pol1(2, keys))
            ch.s = V.Cell(V.H_SCHEMA["scope"], ch.put(at, V.atom_utf8(f"{ch.scope}/SCOPE")),
                          ch.put(at, V.atom_utf8(ch.scope)), h_supersedes=ch.put(at, V.atom_hvec([old.id])),
                          h_loss=ch.put(at, V.atom_utf8("raise the quorum")), slots=(pol, pol, old.slots[2]))
            tip = ch.tip
            c = self.repo.build_candidate_commit(ch.scope, at, [ch.s], [V.Seal.sign(SK[k], ch.s.id, old.id) for k in "ab"],
                                                 parent_commit=tip)
            self.repo.admit_and_advance(ch.scope, c, expected_old=tip)
            return old

        def both(ch, d, pins, edit=None):
            """(the full bundle's accepted, the frame's result), with a projection and an index root that a and b sign."""
            tip, at = ch.tip, {}
            h_in, h_state = self.repo.projection_digests(ch.scope, tip)
            pr = V.Cell(V.H_SCHEMA["projection"], ch.put(at, V.atom_utf8(f"{ch.scope}/proj-{tip[:8]}")), V.H_EMPTY,
                        slots=(ch.put(at, V.atom_utf8(tip)), ch.s.slots[2], h_in, h_state, ch.policy(at, 2, ["a", "b"])))
            ch.commit(at, [pr], [("a", pr), ("b", pr)])
            fr = PS.build_frame_attestation(self.repo, ch.scope, d.id, pr.id)
            fr["root_seals"] = [MV.sign_revindex_root(SK[k], fr["revindex"]["root"], fr["revindex"]["size"], fr["tip"])
                                for k in "ab"]
            if edit:
                edit(fr)
            req = [PK[k] for k in pins]
            full = MV.verify_attestation(V.export_attestation(self.repo, ch.scope, d.id, pr.id), require=req)
            return full["accepted"], MV.verify_frame_attestation(fr, require=req)

        def refused(answer, why):
            full, got = answer
            self.assertEqual((full, got["accepted"], got["accepted_unless_refuted"]), (False, False, False))
            self.assertTrue(any(why in x for x in got["not_clean"]) if why else not got["not_clean"], got["not_clean"])

        ch, d = start("frame-ok", ground)
        full, got = both(ch, d, "ab")
        self.assertEqual((full, got["accepted"], got["not_clean"]), (True, True, []))
        with self.assertRaisesRegex(MV.VarsError, "of the frame's scope"):       # the same objects under another name
            both(ch, d, "ab", lambda fr: fr.update(scope="other"))
        slot = ch.lens()["atoms"][d.h_slot_name].hex()                           # a frame that leaves a name out
        _, got = both(ch, d, "ab", lambda fr: fr["extra_atoms"].remove(slot))
        self.assertEqual((got["accepted"], got["not_clean"]), (False, [f"{d.id.hex()} not shown to be local"]))

        # what the decision rests on was evicted after the endorsements
        ch, d = start("frame-evicted", ground)
        at: dict[bytes, bytes] = {}
        x = MV.parse_hvec(ch.lens()["atoms"][d.h_relies], require_sorted=True)
        e = V.Cell(V.H_SCHEMA["axiom"], ch.put(at, V.atom_utf8("frame-evicted/ev")), ch.put(at, V.atom_utf8("evict")),
                   h_invalidates=ch.put(at, V.atom_hvec(x)))
        ch.commit(at, [e], [("a", e)])
        refused(both(ch, d, "ab"), "evicted")

        # it rests on a decision nobody endorsed: Settled and not Grounded
        ch, d = start("frame-unsettled", lambda ch: ground(ch, judged=True))
        self.assertTrue(ch.lens()["settled"][d.id])
        refused(both(ch, d, "ab"), "needs the full bundle")

        # one endorsement of a quorum that is now two, shown with the scope cell of when it was one
        ch, d = start("frame-epoch", own=False, who=("a",))
        old = rotate(ch)

        def old_epoch(fr):
            fr["epoch"] = old.id.hex()
            fr["scopes"] = [s for s in fr["scopes"] if V.Cell.decode(bytes.fromhex(s)).id == old.id]

        refused(both(ch, d, "a", old_epoch), "reads the scope in force")

        # a withdrew under the old scope and endorses again under the new one; the old scope cell is left out
        ch, d = start("frame-cut", thr=1, who=())
        at = {}
        z = ch.verdict("z", at, d.id, V.H_VERDICT_INVALID, "v")
        ch.commit(at, [z], [("a", z)])
        rotate(ch)
        at = {}
        v = ch.verdict("va", at, d.id, V.H_ATTESTED, "v")
        ch.commit(at, [v], [("a", v), ("b", v)])
        refused(both(ch, d, "a", lambda fr: fr.update(scopes=fr["scopes"][:1])), None)
        full, got = both(ch, d, "b")
        self.assertEqual((full, got["accepted"], got["endorsers"]), (True, True, [PK["b"].hex()]))

        # the only endorsement rests on the decision it endorses: a circle, until another one stands apart from it
        ch, d = start("frame-circle", thr=1, who=())
        at = {}
        v = ch.verdict("va", at, d.id, V.H_ATTESTED, "a", relies=[d.id])
        ch.commit(at, [v], [("a", v)])
        self.assertTrue(ch.lens()["settled"][d.id])
        refused(both(ch, d, "a"), "needs the full bundle")
        at = {}
        v = ch.verdict("vb", at, d.id, V.H_ATTESTED, "b")
        ch.commit(at, [v], [("b", v)])
        full, got = both(ch, d, "b")
        self.assertEqual((full, got["accepted"], len(got["not_clean"])), (True, True, 1))
        full, got = both(ch, d, "a")                                             # a's word still rests on the circle
        self.assertEqual((got["accepted"], got["required_missing"]), (False, [PK["a"].hex()]))

        # a frame is of its projection's tip: a withdrawal after it is in the bundle exported since, and in no frame
        def withdraw_later(fr):
            at: dict[bytes, bytes] = {}
            z = ch.verdict("z", at, d.id, V.H_VERDICT_INVALID, "b")
            ch.commit(at, [z], [("b", z)])

        full, got = both(ch, d, "b", withdraw_later)
        self.assertEqual((full, got["accepted"]), (False, True))
        self.assertFalse(both(ch, d, "b")[1]["accepted"])                        # asked again at a later tip

    def test_152_a_theorem_a_claim_names_is_proved_from_leans_own_axioms(self) -> None:
        """tools/check_axioms.py: a theorem named by a claim is in the built modules, once, and its proof reaches no `sorry` and
        no axiom but Lean's own three. `lake build` only warns of a `sorry`, and a name in a file is no proof."""
        sys.path.insert(0, str(ROOT_DIR / "tools"))
        try:
            import check_axioms as CA
        finally:
            sys.path.remove(str(ROOT_DIR / "tools"))
        printed = ("Vars1.good []\nVars1.std [propext, Classical.choice, Quot.sound]\nVars1.owed [propext, sorryAx]\n"
                   "A.twice []\nB.twice []\nVars1.x_good [mine]\n")
        self.assertEqual(CA.problems(printed, {"good", "std"}), [])
        self.assertEqual(CA.problems(printed, {"owed", "twice", "absent"}), [
            "absent: 0 theorems of this name in the built modules: []", "Vars1.owed: rests on sorryAx",
            "twice: 2 theorems of this name in the built modules: ['A.twice', 'B.twice']"])

    def test_174_the_theorems_claims_name_are_proved_in_the_built_modules(self) -> None:
        """Test 152's rule, asked of Lean itself: it needs every module of the proofs built, which a job of mutants does not
        build, so the two stand apart and that rule's mutants are judged by 152 alone."""
        sys.path.insert(0, str(ROOT_DIR / "tools"))
        try:
            import check_axioms as CA
        finally:
            sys.path.remove(str(ROOT_DIR / "tools"))
        names = CA.named(json.loads((ROOT_DIR / "claims.json").read_text()))
        self.assertGreater(len(names), 100)
        built = ROOT_DIR / "proofs" / ".lake" / "build" / "lib" / "lean"
        if not all((built / f"{m}.olean").exists() for m in CA.MODULES):
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail(f"MINDS_REQUIRE_LEAN=1, and {CA.MODULES} are not built")
            self.skipTest("the proofs are not built (cd proofs && lake build && lake build Vars1Sigma)")
        self.assertEqual(CA.problems(CA.ask(), names), [])
        # and Lean does say so of a proof that is none
        owed = CA.ask("import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\nopen Lean Elab Command\n"
                      "theorem Owed.t : 1 = 2 := sorry\n"
                      "run_cmd do IO.println s!\"Owed.t {(← liftCoreM (collectAxioms `Owed.t)).toList}\"\n")
        self.assertEqual(CA.problems(owed, {"t"}), ["Owed.t: rests on sorryAx"])

    def test_145_non_live_contract_or_decision_is_never_provisional(self) -> None:
        """Pass3.Provisional := Live ∧ ¬Settled: a superseded decision is neither Settled nor Provisional."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms: dict[bytes, bytes] = {V.H_PROVISIONAL: V.atom_utf8("provisional")}
        d0 = V.Cell(
            h_schema=V.H_SCHEMA["decision"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/dec.x")),
            h_payload=self._put_atom(atoms, V.atom_utf8("dec v0")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        c1 = self._admit(atoms, [d0], [V.Seal.sign(self.sk1, d0.id, s0.id)], c0)
        l1 = self.repo.lens("core")
        self.assertTrue(l1["active"][d0.id] and not l1["stale"][d0.id])
        self.assertTrue(l1["provisional"][d0.id])

        d1 = V.Cell(
            h_schema=V.H_SCHEMA["decision"],
            h_slot_name=self._put_atom(atoms, V.atom_utf8("core/dec.x")),
            h_payload=self._put_atom(atoms, V.atom_utf8("dec v1")),
            h_supersedes=self._hv(atoms, [d0.id]),
            h_loss=self._put_atom(atoms, V.atom_utf8("loss: superseded")),
            slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY),
        )
        self._admit(atoms, [d1], [V.Seal.sign(self.sk1, d1.id, s0.id)], c1)
        l2 = self.repo.lens("core")
        self.assertFalse(l2["active"][d0.id])
        self.assertFalse(l2["settled"][d0.id])
        self.assertFalse(l2["provisional"][d0.id])
        self.assertTrue(l2["provisional"][d1.id])

    def test_146_latest_settled_release_is_verifiable_offline(self) -> None:
        """Obligation ba1c174a: the newest Settled release gets a covering projection once settled, and
        offline verification (`verify-attestation`, `verify-frame`, `publish_site`) accepts it with no N+1 release."""
        import importlib.util
        import verify.minds_verify as MV
        ps_spec = importlib.util.spec_from_file_location("publish_site", ROOT_DIR / "tools" / "publish_site.py")
        PS = importlib.util.module_from_spec(ps_spec)
        ps_spec.loader.exec_module(PS)

        mc = self._minds_chain()
        main1 = self._commit_files({"claims.json": b'{"claims": []}\n'}, "main1")
        repo = V.GitVarsRepo(self.repo_path)
        mc.init(self.repo_path, SK["m"])
        mc.join(self.repo_path, SK["m"], PK["b"], "github-actions")
        ok = lambda *a, **kw: (["test_vars1 OK"], True)
        _, rel1 = mc.release(self.repo_path, SK["m"], main1, ["test_vars1 OK"])
        did1 = rel1["decision"]

        # Release 1 is unsettled; once witness verifies it, `witness` also emits P_new.
        done = mc.witness(self.repo_path, SK["b"], "github-actions", checks=ok)
        self.assertEqual([x["verdict"] for x in done], ["ATTESTED"])
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][did1])
        cov = mc.covering_projection(repo, did1)
        self.assertIsNotNone(cov)
        self.assertNotEqual(cov, rel1["projection"], "covering_projection prefers the post-verdict tip")
        self.assertFalse(lens["settled"][cov], "one member emitted and sealed P_new; quorum still awaits co-witness")
        st_mid = mc.status(self.repo_path)
        self.assertIn(f"minds/release/{main1[:12]}", st_mid["uncovered_settled_releases"])

        # Maintainer co-witnesses via CLI `project --key`: settles P_new and is idempotent on repeat.
        key_m = self.repo_path / "m.seed"
        key_m.write_text(SK["m"].hex())
        with unittest.mock.patch.object(mc, "ROOT", self.repo_path), contextlib.redirect_stdout(io.StringIO()) as out:
            code = mc._main(["project", "--key", str(key_m)])
        self.assertEqual(code, 0)
        res = json.loads(out.getvalue())
        self.assertIsNone(res["projection"], "did not emit a duplicate projection")
        self.assertIn(cov.hex(), res["witnessed"])
        self.assertTrue(repo.lens("minds")["settled"][cov])
        self.assertEqual(mc.status(self.repo_path)["uncovered_settled_releases"], [])
        tip_after = repo.ref_commit("minds")
        self.assertIsNone(mc.project(self.repo_path, SK["m"]), "project is idempotent when settled releases are covered")
        self.assertEqual(repo.ref_commit("minds"), tip_after)

        # Publish site from the fixture chain (borrowing compiled wasm/verifier/site assets from ROOT_DIR).
        site_dir = Path(self.tmp.name) / "site_146"
        site_dir.mkdir()
        rules_files = {k: ROOT_DIR / p.relative_to(ROOT_DIR) for k, p in PS.RULES_FILES.items()}
        with unittest.mock.patch.object(PS, "ROOT", self.repo_path), \
                unittest.mock.patch.object(PS, "RULES_FILES", rules_files), \
                unittest.mock.patch("shutil.copy", side_effect=lambda src, dst: shutil.copyfile(
                    ROOT_DIR / "site" / Path(src).name, dst)):
            # copy verify/minds_verify.mjs via temporary path in self.repo_path
            (self.repo_path / "verify").mkdir(exist_ok=True)
            (self.repo_path / "verify" / "minds_verify.mjs").write_bytes((ROOT_DIR / "verify" / "minds_verify.mjs").read_bytes())
            idx = PS.publish(site_dir)
        self.assertEqual(idx["projection"]["id"], cov.hex())
        self.assertEqual(idx["attestation"]["decision"], did1.hex())
        reads = idx["living"]["frame_reads"]
        self.assertNotEqual(repo.ref_commit("minds"), idx["projection"]["tip"])
        self.assertEqual(reads["tip"], idx["projection"]["tip"], "the frames are of the projection shown, not the chain's tip")
        self.assertTrue(reads["decisions"][did1.hex()]["mark"])
        pub_att = json.loads((site_dir / idx["attestation"]["file"]).read_text())
        r_att = MV.verify_attestation(pub_att, require=[PK["m"], PK["b"]])
        self.assertTrue(r_att["accepted"], f"published newest settled release must verify offline: {r_att}")

        # Build signed frame attestation for the same covering projection and check verify-frame accepts it.
        frame_att = PS.build_frame_attestation(repo, mc.SCOPE, did1, cov)
        rev = frame_att["revindex"]
        frame_signed = PS.build_frame_attestation(
            repo, mc.SCOPE, did1, cov,
            root_seals=[
                MV.sign_revindex_root(SK["m"], rev["root"], rev["size"], frame_att["tip"]),
                MV.sign_revindex_root(SK["b"], rev["root"], rev["size"], frame_att["tip"]),
            ],
        )
        r_frame = MV.verify_frame_attestation(frame_signed, require=[PK["m"], PK["b"]])
        self.assertTrue(r_frame["accepted"], r_frame)

        # Reverse order on 3-key roster: member c verifies release 2 -> member m runs project -> witness b co-witnesses without running checks.
        mc.set_threshold(self.repo_path, [SK["m"], SK["b"]], 2)
        mc.join(self.repo_path, [SK["m"], SK["b"]], PK["c"], "charlie")
        _, rel2 = mc.release(self.repo_path, SK["m"], "b" * 40, ["test_vars1 OK"])
        did2 = rel2["decision"]
        # Before did2 settles, a new unwitnessed projection that omits verdicts (or covers earlier state) cannot beat settled P_new2.
        mc.verify_release(self.repo_path, SK["c"], did2, "charlie", checks=ok)
        self.assertTrue(repo.lens("minds")["settled"][did2])
        p_info = mc.project(self.repo_path, SK["m"])
        self.assertIsNotNone(p_info["projection"])
        p2 = bytes.fromhex(p_info["projection"])
        self.assertEqual(mc.witness(self.repo_path, SK["b"], "github-actions", checks=lambda *a, **kw: self.fail("ran")), [])
        self.assertTrue(repo.lens("minds")["settled"][p2])
        self.assertEqual(mc.covering_projection(repo, did2), p2)
        att2 = json.loads(json.dumps(V.export_attestation(repo, mc.SCOPE, did2, p2)))
        self.assertTrue(V.verify_attestation(att2, require=[PK["m"]])["accepted"])
        # Once charlie co-witnesses P2, both [m, c] endorsed did2 AND witnessed P2.
        mc.project(self.repo_path, SK["c"])
        att2_c = json.loads(json.dumps(V.export_attestation(repo, mc.SCOPE, did2, p2)))
        self.assertTrue(V.verify_attestation(att2_c, require=[PK["m"], PK["c"]])["accepted"])

        # Refusal checks: non-roster key is refused, and an unsealed projection whose digests fail recomputation is refused.
        with self.assertRaisesRegex(V.VarsError, "not on the roster"):
            mc.project(self.repo_path, b"\x09" * 32)
        _, rel3 = mc.release(self.repo_path, SK["m"], "c" * 40, ["test_vars1 OK"])
        with unittest.mock.patch.object(V.GitVarsRepo, "projection_digests", return_value=(b"\xaa" * 32, b"\xbb" * 32)):
            with self.assertRaisesRegex(V.VarsError, "does not match this host's recomputation"):
                mc.project(self.repo_path, SK["b"])

    def test_147_a_claim_touched_since_the_release_is_named(self) -> None:
        """tools/claims_touched.py, which the release page's "claims touched" line is (Codex's challenge 27036c1b): a file
        a claim's witness is in touches it though the claim names no file, and a change a later commit took back is still
        a touch. Also: the claim's entry, the file its mutants change, a branch's commit undone before its merge, a merge
        that changes a file itself; what no claim names touches none; no answer for another history or a shallow clone."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("claims_touched", ROOT_DIR / "tools" / "claims_touched.py")
        CT = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(CT)
        root = Path(tempfile.mkdtemp(prefix="vars1-touched-"))
        self.addCleanup(shutil.rmtree, root, ignore_errors=True)
        repo = root / "repo"
        repo.mkdir()

        def git(*args):
            return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false",
                                   *args], check=True, capture_output=True, text=True).stdout.strip()

        def write(**files):
            for name, text in files.items():
                path = repo / {"tests": "test_vars1.py", "lean": "proofs/a/b/T.lean", "spike": "experiments/witness/test_witness.py",
                               "claims": "claims.json", "mutants": "mutants.json", "assurance": "ASSURANCE.md", "spec": "spec.json",
                               "checker": "experiments/witness/frame.py", "code": "code.py", "notes": "notes.md",
                               "burns": "experiments/witness/mutants.json"}[name]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            git("add", "-A")
            git("commit", "-q", "--allow-empty", "-m", "a step")
            return git("rev-parse", "HEAD")
        claims = {"t": {"witnesses": ["test:test_01_a"]}, "l": {"witnesses": ["lean:thm"], "source": "ASSURANCE.md"},
                  "m": {"witnesses": ["witness:test_02_b"], "mutants": ["m-code"], "source": "ASSURANCE.md"},
                  "f": {"witnesses": ["witness:test_02_b"], "mutants": ["m-frame"], "source": "ASSURANCE.md"}}
        doc = lambda c: json.dumps({"claims": [{"id": i, "quote": i, **x} for i, x in c.items()]})  # noqa: E731
        git("init", "-q", "-b", "main")
        texts = {"tests": "    def test_01_a(self):\n", "lean": "theorem thm : True\n", "assurance": "said\n", "code": "x = 1\n"}
        base = write(claims=doc(claims), spec="{}", notes="n", spike="    def test_02_b(self):\n", checker="y = 1\n", **texts,
                     mutants=json.dumps({"m-code": {"file": "code.py"}}), burns=json.dumps({"m-frame": {"file": "frame.py"}}))
        got = lambda a=base, b="HEAD", r=repo: CT.touched(r, a, b)  # noqa: E731
        self.assertEqual(got(), {"claims": {}, "of": 4})
        at = write(notes="nothing a claim names")
        self.assertEqual(got()["claims"], {})
        write(tests=texts["tests"] + "        pass\n")
        self.assertEqual(got(at)["claims"], {"t": ["test_vars1.py"]}, "the witness's file, which the claim does not name")
        at = write(lean=texts["lean"] + "-- a note\n")
        self.assertEqual(got(f"{at}^")["claims"], {"l": ["proofs/a/b/T.lean"]})
        write(assurance="said otherwise\n")
        write(assurance=texts["assurance"])
        self.assertEqual(git("diff", "--name-only", at, "HEAD"), "", "the two trees are one")
        self.assertEqual(sorted(got(at)["claims"]), ["f", "l", "m"], "a change that was taken back is a touch")
        at = write(code="x = 2\n")
        self.assertEqual(got(f"{at}^")["claims"], {"m": ["code.py"]}, "the file a mutant changes")
        at = write(checker="y = 2\n")
        self.assertEqual(got(f"{at}^")["claims"], {"f": ["experiments/witness/frame.py"]}, "the spike's mutants name theirs beside them")
        write(claims=doc({**claims, "t": {**claims["t"], "quote": "more"}}))
        write(claims=doc(claims))
        self.assertEqual(got(at)["claims"], {"t": ["its entry in claims.json"]}, "an entry changed and put back")
        at = write(claims=doc({i: c for i, c in claims.items() if i != "l"}))
        self.assertEqual(got(f"{at}^"), {"claims": {"l": ["its entry in claims.json"]}, "of": 3}, "a claim that is gone")
        git("switch", "-q", "-c", "side")
        write(code="x = 3\n")
        write(code="x = 2\n")
        git("switch", "-q", "main")
        at = write(notes="main goes on")
        git("merge", "-q", "--no-ff", "-m", "merged", "side")
        self.assertEqual(got(at)["claims"], {"m": ["code.py"]}, "undone on its branch before the merge")
        git("switch", "-q", "-c", "other", at)
        write(notes="other notes")
        git("switch", "-q", "main")
        at = git("rev-parse", "HEAD")
        git("merge", "-q", "--no-ff", "--no-commit", "other")
        write(tests=texts["tests"])
        self.assertEqual(len(git("log", "-1", "--format=%P").split()), 2)
        self.assertEqual(got(at)["claims"], {"t": ["test_vars1.py"]}, "a merge that changes a file itself")
        # branches that began before the release (Codex's finding 188986ac on #171): a merge that takes their older side of a
        # file or of an entry undoes what the release had; merged as they are, or brought up to date before, they touch nothing
        old = git("rev-parse", "HEAD")
        mid = write(code="x = 4\n")
        git("switch", "-q", "-c", "older", old)
        write(notes="older notes")
        git("merge", "-q", "--no-ff", "-m", "brought up to date", mid)
        git("switch", "-q", "main")
        released = write(tests=texts["tests"] + "        return\n", claims=doc({**claims, "t": {**claims["t"], "quote": "new"}}))
        git("merge", "-q", "--no-ff", "-m", "merged as it is", "older")
        self.assertEqual(got(released)["claims"], {}, "the older branch lacks what the release had; that is no change since")
        git("reset", "-q", "--hard", released)
        git("merge", "-q", "--no-ff", "--no-commit", "older")
        git("checkout", "-q", "older", "--", "test_vars1.py", "claims.json")
        git("commit", "-q", "-m", "the older side of two files")
        self.assertEqual(got(released)["claims"], {"l": ["its entry in claims.json"], "t": ["test_vars1.py", "its entry in claims.json"]})
        # what a claim rested on for a while only (Codex's finding d7275fa6): its mutant aimed at another file, its witness
        # moved to another, each edited then and all of it put back
        at, aimed = git("rev-parse", "HEAD"), {"m-code": {"file": "code.py"}}
        write(mutants=json.dumps({"m-code": {"file": "notes.md"}}))
        write(notes="edited while the mutant was aimed here")
        write(notes="older notes", mutants=json.dumps(aimed))
        self.assertEqual(git("diff", "--name-only", at, "HEAD"), "")
        self.assertEqual(got(at)["claims"], {"m": ["notes.md"]})
        lean, u = (repo / "proofs" / "a" / "b" / "T.lean").read_text(), repo / "proofs" / "U.lean"
        u.write_text("-- no theorem yet\n")
        at = write(claims=doc(claims))
        u.write_text("theorem thm : True\n")
        write(lean="-- moved\n")
        u.write_text("-- no theorem yet\n")
        write(lean=lean)
        self.assertEqual(git("diff", "--name-only", at, "HEAD"), "")
        self.assertEqual(got(at)["claims"], {"l": ["proofs/U.lean", "proofs/a/b/T.lean"]})
        self.assertEqual(CT.by_what({"a": ["x", "y"], "b": ["y"]}), {"y": 2, "x": 1})
        self.assertIsNone(got("HEAD", base), "the base is no ancestor")
        self.assertIsNone(got("0" * 40))
        subprocess.run(["git", "clone", "-q", "--depth", "2", repo.as_uri(), str(root / "shallow")], check=True, capture_output=True)
        self.assertIsNone(got("HEAD", "HEAD", root / "shallow"), "a shallow clone does not hold the history")
        node = shutil.which("node")
        if node is None:
            self.skipTest("no node on this host")
        # the page says "none" only for a counted zero, else "unknown" (site/since.mjs driftSummary)
        js = ("const m = await import(process.argv[1]); process.stdout.write(JSON.stringify("
              "[{claims_touched_count: 0, claims_of: 4, claims_touched_by: {}}, {claims_touched_count: null, claims_touched_by: null},"
              " {claims_touched: [], claims_touched_count: 0}, {claims_touched_count: 2, claims_of: 4, claims_touched_by: {x: 2}}]"
              ".map((d) => m.driftSummary(d).claimsTouched)))")
        said = subprocess.run([node, "--input-type=module", "-e", js, (ROOT_DIR / "site" / "since.mjs").as_uri()],
                              check=True, capture_output=True, text=True).stdout
        self.assertEqual(json.loads(said), ["none", "unknown", "unknown", "2 of 4, by a change of x (2)"])

    def test_148_lean_exec_cut_matches_power_grounded(self) -> None:
        """`vars1exec` `"CT"` mode (`proofs/Vars1/ExecCut.lean` & `ExecCutProof.lean`) matches
        `GitVarsRepo.power["grounded"]` across test 133's five worlds (`illusion`, `robust`, `apart`, `gain`, `evict`),
        an acceptance-cell frame with a disjoint `acc`-roster member and waiting unlatched edge (exercising
        `accPol`, `roster`, and `backersOn`), and all eligible decisions on `refs/vars/heads/minds`."""
        import test_vars1_props as P
        if not P.EXEC_BIN.exists():
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("MINDS_REQUIRE_LEAN=1, but proofs/.lake/build/bin/vars1exec is not built")
            self.skipTest("proofs/.lake/build/bin/vars1exec is not built")

        names = ("a", "b", "c")
        worlds = {
            "illusion": ("ab", "ac", (("b", "d1"), ("c", "d2")), None),
            "robust": ("abc", "ac", (("b", "d1"), ("c", "d1")), None),
            "apart": ("ab", "ac", (("b", "d1"), ("c", "d2"), ("a", None)), None),
            "gain": ("a", "ac", (("b", "d1"),), None),
            "evict": ("ab", "", (("b", "d1"), ("a", "d1")), "c"),
        }
        for tag, (att1, att2, wits, filer) in worlds.items():
            ch = self._small(f"cut-{tag}", adm=2, acc=2)
            at: dict[bytes, bytes] = {}
            pol = ch.policy(at, 2, names)
            ds = {n: ch.decision(n, at, pol, tier=V.H_PROVISIONAL if n == "d1" and filer else V.H_OWNER)
                  for n in ("d1", "d2", "D")}
            ch.commit(at, list(ds.values()), [(m, x) for x in ds.values() for m in
                                              ((filer,) if x is ds["d1"] and filer else ("a", "b"))])
            at, vs, later = {}, [], []
            for n, att in (("d1", att1), ("d2", att2)):
                for m in att:
                    v = ch.verdict(f"u-{n}-{m}", at, ds[n].id, V.H_ATTESTED, f"{n}-{m}")
                    vs.append((att[-1], v))
                    later += [(m, v)] if m != att[-1] else []
            vs += [(m, ch.verdict(f"w-{m}", at, ds["D"].id, V.H_ATTESTED, f"D-{m}", relies=[ds[on].id] if on else ()))
                   for m, on in wits]
            ch.commit(at, [v for _, v in vs], vs)
            if later:
                ch.commit({}, [], later)
            for target_id in (ds["d1"].id, ds["D"].id):
                py = ch.repo.power(ch.scope, target_id)
                ln = P.lean_cut_power(ch.repo, ch.scope, target_id)
                self.assertEqual(ln["grounded"], py["status"]["grounded"], (tag, target_id.hex()[:8]))
                self.assertEqual(ln["lose"], sorted(py["grounded"]["lose"]), (tag, "lose"))
                self.assertEqual(ln["gain"], sorted(py["grounded"]["gain"]), (tag, "gain"))

        # acceptance-cell frame with adm = 2 of (a,b,c), acc = 2 of (c,p) and a waiting unlatched invalidates edge:
        # exercises distinct accPol, roster = adm | acc (with acc-only key p), and waiting backers
        acc_scope = "cut-acc"
        at = dict(V.STD_SCHEMA_ATOMS)
        at[V.H_LENS_KERNEL_V2] = (ROOT_DIR / "kernel2" / "lens2.wasm").read_bytes()
        put_a = SmallChain.put
        adm_hv = put_a(at, V.atom_hvec(sorted(PK[m] for m in ("a", "b", "c"))))
        acc_hv = put_a(at, V.atom_hvec(sorted(PK[m] for m in ("c", "p"))))
        s_acc = V.Cell(V.H_SCHEMA["scope"], put_a(at, V.atom_utf8(f"{acc_scope}/SCOPE")),
                       put_a(at, V.atom_utf8(acc_scope)),
                       slots=(put_a(at, V.atom_pol1(2, adm_hv)), put_a(at, V.atom_pol1(2, acc_hv)), V.H_LENS_KERNEL_V2))
        self.repo.admit_and_advance(acc_scope, self.repo.build_candidate_commit(
            acc_scope, at, [*V.STD_SCHEMAS.values(), s_acc],
            [V.Seal.sign(SK["a"], s_acc.id, s_acc.id), V.Seal.sign(SK["b"], s_acc.id, s_acc.id)],
            parent_commit=None), expected_old=None)
        ch = SmallChain.attach(self.repo, acc_scope, s_acc.id)
        at = {}
        q_hv = put_a(at, V.atom_hvec([PK["q"]]))
        fb_pol = put_a(at, V.atom_pol1(1, q_hv))
        fb = V.Cell(V.H_SCHEMA["scope"], put_a(at, V.atom_utf8("peerB/SCOPE")), put_a(at, V.atom_utf8("peerB")),
                    slots=(fb_pol, fb_pol, V.H_LENS_KERNEL_V2))
        fx = V.Cell(V.H_SCHEMA["axiom"], put_a(at, V.atom_utf8("peerB/x")), put_a(at, V.atom_utf8("foreign fact")))
        acc_c = V.Cell(V.H_SCHEMA["acceptance"], put_a(at, V.atom_utf8(f"{acc_scope}/acc-target")),
                       fx.id, slots=(put_a(at, V.atom_utf8("peerB")), fb.id))
        pol_d = ch.policy(at, 2, ("a", "b", "c"))
        d_acc = V.Cell(V.H_SCHEMA["decision"], put_a(at, V.atom_utf8(f"{acc_scope}/d-acc")),
                       put_a(at, V.atom_utf8("d-acc")), h_relies=put_a(at, V.atom_hvec([acc_c.id])),
                       slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, pol_d))
        tip0 = ch.tip
        cand1 = self.repo.build_candidate_commit(
            acc_scope, at, [fb, fx, acc_c, d_acc],
            [V.Seal.sign(SK["q"], fb.id, fb.id), V.Seal.sign(SK["q"], fx.id, fb.id),
             V.Seal.sign(SK["a"], acc_c.id, s_acc.id), V.Seal.sign(SK["b"], acc_c.id, s_acc.id),
             V.Seal.sign(SK["a"], d_acc.id, s_acc.id), V.Seal.sign(SK["b"], d_acc.id, s_acc.id)],
            parent_commit=tip0)
        self.repo.admit_and_advance(acc_scope, cand1, expected_old=tip0)
        at = {}
        v_a = ch.verdict("v-a", at, d_acc.id, V.H_ATTESTED, "v-a")
        v_b = ch.verdict("v-b", at, d_acc.id, V.H_ATTESTED, "v-b")
        inv_edge = put_a(at, V.atom_hvec([acc_c.id]))
        ax_w = ch.axiom("wait-acc", at)
        w_acc = V.Cell(ax_w.h_schema, ax_w.h_slot_name, ax_w.h_payload, h_invalidates=inv_edge)
        # w_acc is sealed by "a" and "c" -> admitted, and waits for "p" (not in adm) to latch against acc_c!
        ch.commit(at, [v_a, v_b, w_acc], [("a", v_a), ("b", v_b), ("a", w_acc), ("c", w_acc)])
        py_acc = ch.repo.power(ch.scope, d_acc.id)
        ln_acc = P.lean_cut_power(ch.repo, ch.scope, d_acc.id)
        self.assertEqual(ln_acc["grounded"], py_acc["status"]["grounded"])
        self.assertEqual(ln_acc["lose"], sorted(py_acc["grounded"]["lose"]))
        self.assertEqual(ln_acc["gain"], sorted(py_acc["grounded"]["gain"]))
        self.assertIn([PK["p"].hex()], ln_acc["lose"])

        # live chain: every eligible decision on refs/vars/heads/minds matches GitVarsRepo.power
        live_repo = V.GitVarsRepo(ROOT_DIR)
        tip = live_repo.ref_commit("minds")
        if tip is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            return
        lens = live_repo.lens("minds", at=tip)
        elig = [cid for cid, c in lens["cells"].items()
                if V.parse_utf8(lens["atoms"][c.h_slot_name]).split("/", 1)[0] == "minds"
                and c.h_schema in (V.H_SCHEMA["contract"], V.H_SCHEMA["decision"])
                and c.slots[1] == V.H_EMPTY]
        self.assertGreater(len(elig), 40)
        for cid in elig:
            py_l = live_repo.power("minds", cid, at=tip)
            ln_l = P.lean_cut_power(live_repo, "minds", cid, at=tip)
            self.assertEqual(ln_l["grounded"], py_l["status"]["grounded"], cid.hex()[:10])
            self.assertEqual(ln_l["lose"], sorted(py_l["grounded"]["lose"]), cid.hex()[:10])
            self.assertEqual(ln_l["gain"], sorted(py_l["grounded"]["gain"]), cid.hex()[:10])

    def test_149_lean_exec_pivot_matches_next_predict(self) -> None:
        """`vars1exec` `"PV"` mode (`proofs/Vars1/ExecPivot.lean` & `ExecPivotProof.lean`) matches
        `tools/minds_chain.py:NextTip.predict` across `test_132`'s worlds (at admission threshold 1 and 2,
        covering `attest`, `withdraw`, `witness`, `cosign`, `other`, verifier-id scoping, withdrawn
        endorsers, and non-roster refusal) and all non-seal menu acts on `refs/vars/heads/minds`."""
        import test_vars1_props as P
        if not P.EXEC_BIN.exists():
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("MINDS_REQUIRE_LEAN=1, but proofs/.lake/build/bin/vars1exec is not built")
            self.skipTest("proofs/.lake/build/bin/vars1exec is not built")

        mc = self._minds_chain()
        ska, skb, skc = b"\x07" * 32, b"\x08" * 32, b"\x09" * 32
        pka, pkb, pkc = (V.ed25519_pubkey(k) for k in (ska, skb, skc))
        mc.init(self.repo_path, ska)
        mc.join(self.repo_path, ska, pkb, "bob")
        mc.join(self.repo_path, ska, pkc, "carol")
        _, r1 = mc.release(self.repo_path, ska, "a" * 40, ["test_vars1 OK"])
        repo = V.GitVarsRepo(self.repo_path)
        s = mc.governing_scope(repo)
        atoms: dict[bytes, bytes] = {}
        pol2 = self._pol(atoms, 2, [pka, pkb, pkc])
        put = lambda t: self._put_atom(atoms, V.atom_utf8(t))  # noqa: E731

        def decision(name: str, relies: list, pol: bytes = pol2) -> V.Cell:
            return V.Cell(h_schema=V.H_SCHEMA["decision"], h_slot_name=put(f"minds/decision/{name}"), h_payload=put(name),
                          h_relies=self._hv(atoms, sorted(relies)) if relies else V.H_EMPTY,
                          slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, pol))

        def verdict(d: V.Cell, vid: str, ok: bool = True) -> V.Cell:
            return V.Cell(h_schema=V.H_SCHEMA["verdict"],
                          h_slot_name=put(f"{V.parse_utf8(atoms[d.h_slot_name])}/{vid}/{'ok' if ok else 'invalid'}"),
                          h_payload=d.id, h_attests=self._hv(atoms, [d.id]),
                          slots=(V.H_EMPTY, V.H_ATTESTED if ok else V.H_VERDICT_INVALID, put(vid)))

        d0 = decision("d0", [])
        ds = [decision(f"d{i}", [d0.id]) for i in (1, 2, 3)]
        e = decision("e", [], self._pol(atoms, 2, [pka, pkb]))
        f = decision("f", [])
        va0, vaf = verdict(d0, "alice"), verdict(f, "alice")
        vs = [(verdict(d, "alice"), ska) for d in ds] + [(verdict(d, "bob"), skb) for d in ds]
        again = verdict(ds[0], "alice-again")
        cross = verdict(ds[0], "bob", ok=False)
        own = verdict(f, "alice", ok=False)
        z = self._axiom(atoms, "minds/notice/d3-wrong", "d3 is wrong", invalidates=[ds[2].id])
        new = [(d0, ska), *[(d, ska) for d in ds], (e, ska), (f, ska), (va0, ska), (verdict(e, "alice"), ska),
               (vaf, ska), *vs, (again, ska), (cross, skc), (own, skc), (z, ska)]
        tip = repo.ref_commit("minds")
        c = repo.build_candidate_commit("minds", atoms, [x for x, _ in new], [V.Seal.sign(k, x.id, s) for x, k in new],
                                        parent_commit=tip)
        repo.admit_and_advance("minds", c, expected_old=tip)

        def check_world(nt: object, extra_acts: list) -> None:
            acts = [a for a in nt.menu(every=True) if a["act"] != "seal"] + extra_acts
            ln = P.lean_pivot_predict(nt.repo, mc.SCOPE, acts, at=nt.tip)
            py = [nt.predict(a) for a in acts]
            self.assertEqual(len(ln), len(py))
            for a, lp, pp in zip(acts, ln, py):
                self.assertEqual(lp, pp, (a["act"], a["key"].hex()[:8], a["cell"].hex()[:8]))

        nt1 = mc.NextTip(self.repo_path)
        outsider = V.ed25519_pubkey(b"\x0a" * 32)
        outsider_acts = [
            {"act": "attest", "key": outsider, "cell": d0.id},
            {"act": "withdraw", "key": outsider, "cell": ds[1].id,
             "vid": nt1.cells[next(iter(nt1.lens["counted_witnesses"][ds[1].id]))].slots[2]},
            {"act": "witness", "key": outsider, "cell": r1["projection"]},
            {"act": "cosign", "key": outsider, "cell": va0.id},
            {"act": "other", "key": outsider, "cell": d0.id},
        ]
        # Refused non-adm acts must return {"refused": True} in both NextTip and vars1exec PV.
        for oa in outsider_acts[:2]:
            self.assertEqual(nt1.predict(oa), {"refused": True})
        check_world(nt1, outsider_acts)

        # Admission threshold 2 world: a single adm key's attest/withdraw still succeeds.
        mc.set_threshold(self.repo_path, [ska, skb], 2)
        nt2 = mc.NextTip(self.repo_path)
        check_world(nt2, [])

        # Live chain: all non-seal acts on refs/vars/heads/minds.
        live_repo = V.GitVarsRepo(ROOT_DIR)
        live_tip = live_repo.ref_commit("minds")
        if live_tip is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            return
        nt_live = mc.NextTip(ROOT_DIR)
        live_acts = [a for a in nt_live.menu(every=False) if a["act"] != "seal"]
        self.assertGreater(len(live_acts), 100)
        ln_live = P.lean_pivot_predict(nt_live.repo, mc.SCOPE, live_acts, at=nt_live.tip)
        for a, lp in zip(live_acts, ln_live):
            self.assertEqual(lp, nt_live.predict(a), (a["act"], a["key"].hex()[:8], a["cell"].hex()[:8]))

    def test_150_lean_exec_lag_matches_vars1_lag(self) -> None:
        """`vars1exec` `"LG"` mode (`proofs/Vars1/ExecLag.lean` & `ExecLagProof.lean`, plus
        `MorphismPass3.lean`) matches `vars1.lag` across all `follow` outcomes (`drop-acceptance`,
        `invalidate-source-here`, `accept`, `cross-seal`, `out-of-reach`, `None`), `edges_there_only` with
        both `source_here=False` and `source_here=True`, `edges_here_only`, multi-hop `pinned_by` and
        `rests_here`, `H_OWNER` vs `H_PROVISIONAL` policy fallback on waiting `supersedes`, historical
        `at` queries, and cross-scope Pass 3 `Settled` agreement / fallback divergence."""
        import test_vars1_props as P
        if not P.EXEC_BIN.exists():
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("MINDS_REQUIRE_LEAN=1, but proofs/.lake/build/bin/vars1exec is not built")
            self.skipTest("proofs/.lake/build/bin/vars1exec is not built")

        here, there = self._two_scopes()
        check = lambda at=None: self.assertEqual(
            P.lean_lag(self.repo, "alpha", self.repo, "beta", at=at),
            V.lag(self.repo, "alpha", self.repo, "beta", at=at),
            f"at={at}",
        )

        at: dict[bytes, bytes] = {}
        pol_b = there.policy(at, 2, ["p", "q", "c"])
        x = there.axiom("x", at)
        y = there.axiom("y", at)
        z = there.axiom("z", at)
        base = there.axiom("base", at)
        mid = there.axiom("mid", at, relies=[base.id])
        d_own = there.decision("d-own", at, pol_b, tier=V.H_PROVISIONAL)
        d_owner_old = V.Cell(
            V.H_SCHEMA["decision"], there.put(at, V.atom_utf8("beta/decision/owner-rebind")),
            there.put(at, V.atom_utf8("owner-v0")), slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, pol_b),
        )
        d_prov_old = there.decision("prov-rebind", at, pol_b, tier=V.H_PROVISIONAL)
        d_fall = there.decision("d-fall", at, V.H_EMPTY, tier=V.H_OWNER)
        cells_b = [x, y, z, base, mid, d_own, d_owner_old, d_prov_old, d_fall]
        there.commit(at, cells_b, [(k, c) for c in cells_b for k in ("p", "q")])
        tip_old = there.tip

        # Import x, y, z, base, mid (accept only mid -> multi-hop pinned_by reaches base), d_owner_old, d_prov_old.
        accs_xyz = dict(zip("xyz", self._import(here, there, [x, y, z])))
        [acc_mid] = self._import(here, there, [base, mid], accept=[mid])
        self._import(here, there, [d_owner_old, d_prov_old])
        at = {}
        mine = here.axiom("mine", at, relies=[x.id])
        ours = here.axiom("ours", at, relies=[mine.id])
        here.commit(at, [mine, ours], [("a", mine), ("a", ours)])
        check()

        # 1. drop-acceptance + multi-hop rests_here + edges_there_only(source_here=False)
        wx = self._notice(there, "wx", [x.id], ["p", "q"])
        r1 = P.lean_lag(self.repo, "alpha", self.repo, "beta")
        self.assertEqual(r1, V.lag(self.repo, "alpha", self.repo, "beta"))
        rx = next(r for r in r1["lag"] if r["cell"] == x.id.hex())
        self.assertEqual((rx["follow"], rx["edges_there_only"][0]["source_here"]), ("drop-acceptance", False))
        self.assertEqual(rx["rests_here"], sorted([mine.id.hex(), ours.id.hex()]))

        # 2. Drop pin on x -> follow=None; then import wx without cross-seal -> edges_there_only(source_here=True)
        self._notice(here, "drop-x", [accs_xyz["x"].id], ["a"])
        r2 = P.lean_lag(self.repo, "alpha", self.repo, "beta")
        self.assertEqual(r2, V.lag(self.repo, "alpha", self.repo, "beta"))
        self.assertIsNone(next(r for r in r2["lag"] if r["cell"] == x.id.hex())["follow"])
        self._import(here, there, [wx], accept=[])
        r2b = P.lean_lag(self.repo, "alpha", self.repo, "beta")
        self.assertEqual(r2b, V.lag(self.repo, "alpha", self.repo, "beta"))
        self.assertTrue(next(r for r in r2b["lag"] if r["cell"] == x.id.hex())["edges_there_only"][0]["source_here"])

        # 3. invalidate-source-here on y
        wy = self._notice(there, "wy", [y.id], ["c"])
        self._import(here, there, [wy], cross=[wy])
        check()
        self.assertEqual(next(r for r in P.lean_lag(self.repo, "alpha", self.repo, "beta")["lag"]
                              if r["cell"] == y.id.hex())["follow"], "invalidate-source-here")

        # 4. accept on z (and verify multi-hop pinned_by on base)
        self._notice(here, "drop-z", [accs_xyz["z"].id], ["a"])
        self._notice(there, "w-base", [base.id], ["p", "q"])
        check()
        lag_rows = {r["cell"]: r for r in P.lean_lag(self.repo, "alpha", self.repo, "beta")["lag"]}
        self.assertEqual(lag_rows[z.id.hex()]["follow"], "accept")
        self.assertEqual(lag_rows[base.id.hex()]["pinned_by"], [acc_mid.id.hex()])

        # 5. cross-seal on H_OWNER decision (uses alpha's adm policy despite pol_b in slots[3]) vs out-of-reach on H_PROVISIONAL
        def rebind(old: V.Cell, text: str) -> V.Cell:
            atoms_t = self.repo.read_cas_tree(there.tip)[0]
            at_r = {h: atoms_t[h] for h in (old.h_slot_name, *old.slots) if h in atoms_t}
            nc = V.Cell(old.h_schema, old.h_slot_name, there.put(at_r, V.atom_utf8(text)),
                        h_supersedes=there.put(at_r, V.atom_hvec([old.id])),
                        h_loss=there.put(at_r, V.atom_utf8("rebound")), slots=old.slots)
            there.commit(at_r, [nc], [("p", nc), ("q", nc)])
            return nc

        d_owner_new = rebind(d_owner_old, "owner-v1")
        d_prov_new = rebind(d_prov_old, "prov-v1")
        self._import(here, there, [d_owner_new, d_prov_new], cross=[])
        check()
        lag_rows2 = {r["cell"]: r for r in P.lean_lag(self.repo, "alpha", self.repo, "beta")["lag"]}
        self.assertEqual(lag_rows2[d_owner_new.id.hex()]["follow"], "cross-seal")
        self.assertEqual(lag_rows2[d_prov_new.id.hex()]["follow"], "out-of-reach")

        # 6. Historical query at tip_old
        check(at=tip_old)

        # 7. Cross-scope Pass 3 Settled agreement (own policy + withdrawal) and fallback divergence (MorphismPass3)
        at = {}
        va = there.verdict("va-own", at, d_own.id, V.H_ATTESTED, "pe")
        vb = there.verdict("vb-own", at, d_own.id, V.H_ATTESTED, "qu")
        vf = there.verdict("vf-fall", at, d_fall.id, V.H_ATTESTED, "qu")
        there.commit(at, [va, vb, vf], [("p", va), ("q", va), ("p", vb), ("q", vb), ("p", vf), ("q", vf)])
        self._import(here, there, [d_own, d_fall, va, vb, vf])
        check()
        self.assertEqual((here.lens()["settled"][d_own.id], there.lens()["settled"][d_own.id]), (True, True))
        self.assertEqual((here.lens()["settled"][d_fall.id], there.lens()["settled"][d_fall.id]), (False, True))
        at = {}
        no_a = there.verdict("no-a", at, d_own.id, V.H_VERDICT_INVALID, "pe")
        no_b = there.verdict("no-b", at, d_own.id, V.H_VERDICT_INVALID, "qu")
        there.commit(at, [no_a, no_b], [("p", no_a), ("q", no_a), ("p", no_b), ("q", no_b)])
        self._import(here, there, [no_a, no_b])
        check()
        self.assertEqual((here.lens()["settled"][d_own.id], there.lens()["settled"][d_own.id]), (False, False))

    def test_153_the_lean_lens_tells_custom_schemas_apart(self) -> None:
        """A question may expect a schema of its scope's own. An answer of another custom schema does not settle it, in the lens
        or in the Lean oracle (`Schema.other` keeps the schema's identity); an answer of the expected one does, in both."""
        import test_vars1_props as P
        if not P.EXEC_BIN.exists():
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("MINDS_REQUIRE_LEAN=1, but proofs/.lake/build/bin/vars1exec is not built")
            self.skipTest("proofs/.lake/build/bin/vars1exec is not built")
        for rules in (V.H_LENS_KERNEL, V.H_LENS_KERNEL_V2):
            ch = SmallChain(self.repo, f"qs{'2' if rules == V.H_LENS_KERNEL_V2 else '1'}", ("a", "b"), 1, 1, rules)
            at: dict[bytes, bytes] = {}
            put = lambda text: ch.put(at, V.atom_utf8(text))  # noqa: E731
            x, y = (V.Cell(V.H_META_SCHEMA, put(f"{ch.scope}/schema/{n}"), V.H_EMPTY, slots=(put("note:utf8"),)) for n in "xy")
            ch.commit(at, [x, y], [("a", x), ("a", y)])
            at = {}
            q = V.Cell(V.H_SCHEMA["question"], put(f"{ch.scope}/question/q"), put("q"), slots=(x.id, V.H_EMPTY))
            ch.commit(at, [q], [("a", q)])
            for schema, answered in ((y, False), (x, True)):
                at = {}
                w = V.Cell(schema.id, put(f"{ch.scope}/answer/{answered}"), put("an answer"),
                           h_attests=ch.put(at, V.atom_hvec([q.id])), slots=(put("note"),))
                ch.commit(at, [w], [("a", w)])
                lens = ch.lens()
                self.assertEqual((lens["settled"][q.id], lens["grounded"][q.id]), (answered, answered))
                raw = P.kernel_runner(rules).run(lens["kernel_input"])
                self.assertEqual(P.lean_checks(lens["kernel_input"], raw, lens), [], (ch.scope, answered))

    def test_154_the_site_calls_settled_only_what_the_lens_settles(self) -> None:
        """The published index says of each decision whether it is Settled at the projection's tip. A decision that is only
        Active, one key of two behind it, is not; the release's own decision is no exception."""
        import importlib.util
        spec = importlib.util.spec_from_file_location("publish_site", ROOT_DIR / "tools" / "publish_site.py")
        PS = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(PS)
        ch = self._small("live", members=("a", "b"))
        at: dict[bytes, bytes] = {}
        pol = ch.policy(at, 2, ["a", "b"])
        ds = [ch.decision(n, at, pol) for n in ("done", "waiting")]
        ch.commit(at, ds, [("a", d) for d in ds])
        at = {}
        vs = [(k, ch.verdict(f"v{i}{k}", at, d.id, V.H_ATTESTED, f"{i}-{k}")) for i, d in enumerate(ds) for k in "ab"[:2 - i]]
        ch.commit(at, [v for _, v in vs], vs)
        tip, at = ch.tip, {}
        h_in, h_state = self.repo.projection_digests(ch.scope, tip)
        pr = V.Cell(V.H_SCHEMA["projection"], ch.put(at, V.atom_utf8(f"{ch.scope}/proj")), V.H_EMPTY,
                    slots=(ch.put(at, V.atom_utf8(tip)), ch.s.slots[2], h_in, h_state, ch.policy(at, 2, ["a", "b"])))
        ch.commit(at, [pr], [("a", pr), ("b", pr)])
        lens = self.repo.lens(ch.scope, at=tip)
        self.assertTrue(all(lens["active"][d.id] for d in ds))
        proj = V.export_projection(self.repo, ch.scope, pr.id)
        for released in ds:
            got = PS._frame_reads_meta(self.repo, ch.scope, proj, released.id, {})["decisions"]
            self.assertEqual({k: v["settled"] for k, v in got.items()}, {ds[0].id.hex(): True, ds[1].id.hex(): False})

    def test_155_on_random_histories_a_frame_accepts_only_what_the_lens_grounds(self) -> None:
        """Test 151 holds the cases somebody thought of. This one lets a seeded generator write the history: decisions and
        verdicts rest on anything, themselves included, and cells are evicted, replaced and withdrawn. On every decision the
        full bundle says what the lens says, a signed frame says yes only there, and the JavaScript verifier gives the same
        answer. Scopes do not rotate here: 151 holds that."""
        import minds_verify as MV
        spec = importlib.util.spec_from_file_location("publish_site", ROOT_DIR / "tools" / "publish_site.py")
        PS = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(PS)
        seen: collections.Counter = collections.Counter()
        frames = []

        def walk(seed: int, steps: int) -> "SmallChain":
            rnd = random.Random(seed)
            ch = self._small(f"walk{seed}", members=("a", "b", "c"))
            decisions: list = []
            every: list = []

            def step(i: int, kind: str) -> None:
                at: dict[bytes, bytes] = {}
                some = lambda xs, ns: [x.id for x in rnd.sample(xs, min(len(xs), rnd.choice(ns)))]
                if kind == "ground":
                    x = ch.axiom(f"x{i}", at, relies=some(every, (0, 1)))
                elif kind == "decision":
                    pol = ch.policy(at, rnd.choice((1, 1, 1, 2)), "abc") if rnd.random() < 0.9 else V.H_EMPTY
                    x = ch.decision(f"d{i}", at, pol, relies=some(every[:4], (0, 1, 2)))
                elif kind == "evict":
                    hit = ch.put(at, V.atom_hvec([rnd.choice(every[:4]).id]))
                    how = {"h_invalidates": hit} if rnd.random() < 0.5 else \
                        {"h_retires": hit, "h_loss": ch.put(at, V.atom_utf8("gone"))}
                    x = V.Cell(V.H_SCHEMA["axiom"], ch.put(at, V.atom_utf8(f"{ch.scope}/e{i}")),
                               ch.put(at, V.atom_utf8("evict")), **how)
                else:
                    d = rnd.choice(decisions)
                    on = [d.id] if rnd.random() < 0.4 else some(every, (0, 0, 1))
                    x = ch.verdict(f"v{i}", at, d.id, V.H_ATTESTED if kind == "attest" else V.H_VERDICT_INVALID,
                                   rnd.choice("xy"), relies=on)
                ch.commit(at, [x], [(k, x) for k in rnd.sample("abc", rnd.choice((1, 1, 2)))])
                every.append(x)
                if kind == "decision":
                    decisions.append(x)

            for i in range(steps):
                kind = ("ground", "decision", "decision", "ground")[i] if i < 4 else rnd.choice(
                    ["ground", "decision", "decision"] + ["attest"] * 7 + ["invalid", "evict"])
                try:
                    step(i, kind)
                except V.VarsError:                                      # the gate leaves it out, as it would a member's
                    pass
            return ch

        for seed in range(1, 9):
            ch = walk(seed, 24)
            lens, tip, at = ch.lens(), ch.tip, {}
            h_in, h_state = self.repo.projection_digests(ch.scope, tip)
            pr = V.Cell(V.H_SCHEMA["projection"], ch.put(at, V.atom_utf8(f"{ch.scope}/proj")), V.H_EMPTY,
                        slots=(ch.put(at, V.atom_utf8(tip)), ch.s.slots[2], h_in, h_state, ch.policy(at, 1, "a")))
            ch.commit(at, [pr], [("a", pr)])
            for d in [i for i, c in lens["cells"].items() if c.h_schema == V.H_SCHEMA["decision"]]:
                full = MV.verify_attestation(V.export_attestation(self.repo, ch.scope, d, pr.id))
                fr = PS.build_frame_attestation(self.repo, ch.scope, d, pr.id)
                fr["root_seals"] = [MV.sign_revindex_root(SK["a"], fr["revindex"]["root"], fr["revindex"]["size"], tip)]
                got = MV.verify_frame_attestation(fr)
                frames.append((fr, got))
                self.assertEqual(full["accepted"], lens["grounded"][d], (seed, d.hex()))
                self.assertFalse(got["accepted"] and not full["accepted"], (seed, d.hex(), got["endorsers"]))
                circle = any(c.h_payload == d and c.h_relies != V.H_EMPTY and d in V.parse_hvec(lens["atoms"][c.h_relies])
                             for c in lens["cells"].values() if c.h_schema == V.H_SCHEMA["verdict"])
                seen["both yes" if got["accepted"] else "left to the full bundle" if full["accepted"] else "both no"] += 1
                seen["settled by a circle"] += circle and lens["settled"][d] and not lens["grounded"][d]
        for case in ("both yes", "both no", "left to the full bundle", "settled by a circle"):
            self.assertGreater(seen[case], 1, f"too few to say anything: {dict(seen)}")
        node = shutil.which("node")
        if node is None:
            self.skipTest("no node: the Python file was held, the JavaScript one was not")
        js = ("import {readFileSync} from 'fs'; const M = await import(process.argv[1]); const out = [];"
              "for (const f of JSON.parse(readFileSync(0))) out.push(await M.verifyFrameAttestation(f));"
              "console.log(JSON.stringify(out));")
        said = subprocess.run([node, "--input-type=module", "-e", js, (ROOT_DIR / "verify" / "minds_verify.mjs").as_uri()],
                              input=json.dumps([f for f, _ in frames]), capture_output=True, text=True)
        self.assertEqual(said.returncode, 0, said.stderr[-500:])
        for (f, want), got in zip(frames, json.loads(said.stdout), strict=True):
            self.assertEqual(got, want, f["decision"])

    def test_156_both_offline_verifiers_read_random_worlds_alike(self) -> None:
        """Bundles nobody's chain made (tools/verify_worlds.py), signed whole, with odd rosters, cells, numbers and
        proofs among them: verify/minds_verify.py and verify/minds_verify.mjs answer each in the same bytes, and two histories
        stand alike whichever is named first. Then what such worlds showed on 2026-12-23, each as a case of its own: a number
        cut to 32 bits, a yes that is an empty list, a leaf that is no object, rosters that contradict each other."""
        import importlib.util
        import minds_verify as MV
        spec = importlib.util.spec_from_file_location("verify_worlds", ROOT_DIR / "tools" / "verify_worlds.py")
        W = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(W)
        self.assertIsNotNone(shutil.which("node"), "the JavaScript verifier is asked under Node")
        got = W.compare(0, 40)
        self.assertGreater(got["answered"], 200)
        self.assertEqual((got["differences"], got["turned"]), (0, 0), json.dumps([got["first"], got["odd"]], indent=1)[:3000])
        vectors = json.loads((ROOT_DIR / "verify" / "vectors.json").read_text())["vectors"]
        held = {v["source"] for v in vectors}
        self.assertEqual({f"worlds: {k} {s}" for k, seeds in W.SEEDS.items() for s in seeds} - held, set(),
                         "a chosen world is not in verify/vectors.json: export again")
        kept = W.recorder()
        for name, fn, bundles in W.repaired():
            kept.call(fn, bundles, [], (), f"repaired: {name}")
        asked = lambda v: json.dumps({k: x for k, x in v.items() if k != "answer"}, sort_keys=True)  # noqa: E731
        self.assertEqual({asked(v) for v in kept.vectors} - {asked(v) for v in vectors}, set(),
                         "a repaired difference is not in verify/vectors.json: export again")

        # a proof that refutes a root, and the same proof with one member spoiled
        seed = next(s for s in range(1000) for _, (b,), _ in W.fraud(s) if type(b.get("size")) is int and self._refutes(MV, b))
        rec = W.recorder()
        def judged(change):
            b = W.fraud(seed)[0][1][0]
            change(b)
            rec.call("judge_portable", (b,), [], (), "spoiled")
            try:
                return MV.judge_portable(b)["refuted"]
            except MV.VarsError as e:
                return str(e)
            except Exception as e:  # noqa: BLE001 - a crash is an answer too, and never the one asked for
                return repr(e)
        self.assertIs(judged(lambda b: None), True)
        for more in (2**31, 2**32, 2**33):              # the leaf is under a root of the true size alone
            self.assertIs(judged(lambda b: b.update(size=b["size"] + more)), False)
        for size in (2**53, 2**64 + 1, -1, True):
            self.assertIn("at most 2^53-1", judged(lambda b: b.update(size=size)))
        for yes in ([], {}, 1, 0, None, "false"):
            self.assertEqual(judged(lambda b: b["fraud"].update(omits=yes)), "fraud omits must be true or false")
        self.assertEqual(judged(lambda b: b["fraud"].update(leaf="x")), "fraud leaf must be an object")
        for proofs in ("x", [1], {}):
            self.assertEqual(judged(lambda b: b["fraud"].update(proofs=proofs)), "fraud proofs must be a list of objects")
        self.assertIs(judged(lambda b: b["fraud"]["proofs"][0].update(where={})), False)
        self.assertIs(judged(lambda b: b["fraud"]["proofs"][0].update(id=[])), False)

        # of several cells a frame lacks, the refusal names the one of the smallest id, not whichever a set gave first
        for seed in range(400):
            b = next((bs[0] for _, bs, _ in W.frame(seed)), {})
            leaf = next((x for x in b.get("revindex", {}).get("leaves", []) if isinstance(x, dict) and x.get("key") == b.get("decision")), {})
            judges = sorted({*(leaf.get("attests") or []), *(leaf.get("payload") or [])})
            if len(judges) < 4 or "accepted" not in self._answer(MV.verify_frame_attestation, b):
                continue
            b["revindex"]["cells"] = [c for c in b["revindex"]["cells"] if hashlib.sha256(bytes.fromhex(c)).hexdigest() not in judges]
            self.assertEqual(self._answer(MV.verify_frame_attestation, b), f"no cell {judges[0][:12]}")
            rec.call("verify_frame_attestation", (b,), [], (), "without its judges")
            break
        else:
            self.fail("no world with four judges")

        # one history under one tip, told twice: in the same bytes; with a policy more; with its seals in another order
        def told(rules, change=lambda w: None):
            w = W.World("told")
            w.fill(7, V.H_LENS_KERNEL)
            wpol = min(w.pols)
            change(w)
            w.r = random.Random(1)
            return w.projection(rules, wpol=wpol)
        plain = told(V.H_LENS_KERNEL)
        for change, rules, want in ((lambda w: None, V.H_LENS_KERNEL, "same"), (lambda w: None, V.H_LENS_KERNEL_V2, "same"),
                                    (lambda w: w.pols.update({min(w.atoms): (1, [0])}), V.H_LENS_KERNEL_V2, "forked"),
                                    (lambda w: w.seals.reverse(), V.H_LENS_KERNEL, "forked")):
            for sides in ((plain, told(rules, change)), (told(rules, change), plain)):
                self.assertEqual(MV.compare_projections(*sides)["relation"], want)
                rec.call("compare_projections", sides, [], (), "told twice")
        said = W.ask(rec)
        self.assertEqual((said["answered"], said["differences"]), (len(rec.vectors), 0), json.dumps(said["first"], indent=1)[:3000])

        # two histories, as facts: one cell, sealed at commit 1, and the rosters each side says it has
        def side(pols, key, commits=2):
            scope = {"id": b"s", "origin": 0, "schema": MV.H_SCHEMA["scope"], "birth": 0}
            return {"commits": commits, "cells": [scope], "pols": pols, "seals": [(0, 0, key, 1)], "encoding": "v1"}
        def stand(a, b):
            back = MV.compare_histories(b, a)
            there = MV.compare_histories(a, b)
            self.assertEqual(there, (back[0] if back[0] in ("same", "forked") else {"extends": "behind", "behind": "extends"}[back[0]], back[1]))
            return there
        p, q = b"p", b"q"
        self.assertEqual(stand(side({p: (1, [0, 1])}, 0), side({p: (1, [0, 1])}, 0)), ("same", None))
        self.assertEqual(stand(side({p: (1, [0, 1])}, 0), side({p: (1, [1, 2])}, 1)), ("same", None))   # a key joined: indices shift
        self.assertEqual(stand(side({p: (1, [0, 1])}, 0), side({p: (1, [0, 1])}, 1)), ("forked", 1))    # another key's seal
        # a policy one side lacks is a fork by itself, and does not hide at which commit the seals already part
        self.assertEqual(stand(side({p: (1, [0, 1]), q: (1, [0])}, 0), side({p: (1, [0, 1])}, 1)), ("forked", 1))
        self.assertEqual(stand(side({p: (1, [0, 1]), q: (1, [0])}, 0), side({p: (1, [0, 1])}, 0)), ("forked", None))
        self.assertEqual(stand(side({p: (1, [0, 1]), q: (1, [0])}, 0, 3), side({p: (1, [0, 1])}, 0)), ("behind", None))
        # one key paired with two: a fork, and no commit is named that the inputs do not name
        for a, b in (([0, 1], [1, 0]), ([1, 0], [0, 1])):
            self.assertEqual(stand(side({p: (1, [0, 1]), q: (1, a)}, 0), side({p: (1, [0, 1]), q: (1, b)}, 0)), ("forked", None))
        self.assertEqual(stand(side({p: (1, [0]), q: (1, [0])}, 0), side({p: (1, [1]), q: (1, [2])}, 0)), ("forked", None))
        self.assertEqual(stand(side({p: (1, [0]), q: (1, [1])}, 0), side({p: (1, [0]), q: (1, [0])}, 0)), ("forked", None))
        self.assertEqual(stand(side({p: (1, [0, 1])}, 0), side({p: (1, [0])}, 0)), ("forked", None))

    def test_157_hypotheses_side_by_side_are_the_same_what_ifs(self) -> None:
        """`what-if A --versus B` supposes each hypothesis alone: every report is the one a separate `what-if` gives,
        what all of them take in the same way is `shared`, the rest is `differing` with what becomes of it under each,
        and the chain does not move."""
        mc = self._minds_chain()
        sk, sk2 = b"\x07" * 32, b"\x08" * 32
        mc.init(self.repo_path, sk)
        mc.join(self.repo_path, sk, V.ed25519_pubkey(sk2), "second")
        _, r = mc.release(self.repo_path, sk, "a" * 40, ["lake build OK", "test_vars1 OK"])
        mc.verify_release(self.repo_path, sk2, r["decision"], "second",
                          checks=lambda *a, **kw: (["lake build OK", "test_vars1 OK"], True))
        repo = V.GitVarsRepo(self.repo_path)
        lens = repo.lens("minds")
        named = {V.parse_utf8(lens["atoms"][c.h_slot_name]): cid for cid, c in lens["cells"].items()}
        tag = "minds/release/" + "a" * 12
        verdict = f"{tag}/second/attested"
        m0, m1, own = named[f"{verdict}/check/00"], named[f"{verdict}/check/01"], named[f"{tag}/check/01"]
        refs = lambda: subprocess.check_output(["git", "for-each-ref"], cwd=self.repo_path)  # noqa: E731
        before = refs()

        def compare(*hyps, signer=sk, **kw):
            doc = mc.what_if_versus(self.repo_path, signer, [list(h) for h in hyps], **kw)
            self.assertEqual([h["cells"] for h in doc["hypotheses"]], [[c.hex() for c in h] for h in hyps])
            for h, x in zip(hyps, doc["hypotheses"]):
                alone = mc.what_if(self.repo_path, signer, list(h), **kw)
                for k in ("lost", "held", "digest", "context", "transcript", "hypothesis", "tip", "scope"):
                    self.assertEqual(x["report"][k], alone[k], k)
            # nothing any of them takes is left out, and nothing is told twice
            rows = [x["cell"] for x in doc["shared"] + doc["differing"]]
            self.assertEqual(sorted(rows), sorted({x["cell"] for h in doc["hypotheses"] for x in h["report"]["lost"]}))
            return doc, {x["name"]: x for x in doc["shared"]}, {x["name"]: x["under"] for x in doc["differing"]}

        # two checks of one member: either takes its verdict and the release's Settled, each takes itself
        doc, shared, differing = compare([m0], [m1])
        self.assertEqual(doc["tip"], repo.ref_commit("minds"))
        self.assertEqual(set(shared), {verdict, tag})
        self.assertEqual((shared[tag]["before"], shared[tag]["after"]), ({"settled": True}, {"settled": False}))
        self.assertEqual(set(differing), {f"{verdict}/check/00", f"{verdict}/check/01"})
        self.assertEqual([x["outcome"] for x in differing[f"{verdict}/check/00"]], ["lost", "untouched"])
        self.assertEqual([x["outcome"] for x in differing[f"{verdict}/check/01"]], ["untouched", "lost"])

        # three: the release falls under each, but not in the same way, so it is no shared loss
        _, shared, differing = compare([m0], [own], [m1, own])
        self.assertNotIn(tag, shared)
        self.assertEqual([x["outcome"] for x in differing[tag]], ["lost"] * 3)
        self.assertEqual(differing[tag][0]["after"], {"settled": False})
        self.assertEqual([x["after"].get("stale") for x in differing[tag]], [None, True, True])
        self.assertEqual([x["outcome"] for x in differing[verdict]], ["lost", "untouched", "lost"])

        # the member runs its check again: the release is held under the first and falls under the second
        _, shared, differing = compare([m0], [own], signer=sk2, restore=True)
        self.assertEqual([x["outcome"] for x in differing[tag]], ["held", "lost"])
        # no key at all: the same comparison, supposed
        pk2 = V.ed25519_pubkey(sk2)
        sup, _, _ = compare([m0], [m1], signer=None, assume=[pk2])
        self.assertEqual((sup["shared"], sup["differing"]), (doc["shared"], doc["differing"]))
        self.assertEqual({h["report"]["context"]["mode"] for h in sup["hypotheses"]}, {"assumed"})

        with self.assertRaisesRegex(V.VarsError, "at least two"):
            mc.what_if_versus(self.repo_path, sk, [[m0]])
        with self.assertRaisesRegex(V.VarsError, "given twice"):
            mc.what_if_versus(self.repo_path, sk, [[m0, m1], [m1, m0]])
        # reports of two tips are not compared
        tips = iter(("1" * 40, "2" * 40))
        with unittest.mock.patch.object(mc, "what_if", lambda *a, **kw: {"tip": next(tips), "lost": [], "held": []}):
            with self.assertRaisesRegex(V.VarsError, "the chain moved"):
                mc.what_if_versus(self.repo_path, sk, [[m0], [m1]])

        # the command line: one signer for every hypothesis, wherever it stands
        pk = pk2.hex()
        for args in ([m0.hex(), "--versus", m1.hex(), own.hex(), "--assume", pk],
                     ["--assume", pk, m0.hex(), "--versus", m1.hex(), own.hex()],
                     [m0.hex(), "--assume", pk, "--restore", "--versus", m1.hex(), own.hex()]):
            self.assertEqual(mc.what_if_versus_args(self.repo_path, args), ([[m0], [m1, own]], None, [pk2]))
        for args in ([m0.hex(), "--versus"], ["--versus", m0.hex()], [m0.hex(), "--versus", "--versus", m1.hex()]):
            with self.assertRaisesRegex(V.VarsError, "at least one cell"):
                mc.what_if_versus_args(self.repo_path, [*args, "--assume", pk])
        with unittest.mock.patch.object(mc, "ROOT", self.repo_path), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(mc._main(["what-if", m0.hex(), "--versus", own.hex(), "--assume", pk, "--restore"]), 0)
        # a candidate commit carries the time it was built, so the reports are compared by their transcripts
        said = lambda d: (d["shared"], d["differing"], [h["report"]["transcript"] for h in d["hypotheses"]])  # noqa: E731
        self.assertEqual(said(json.loads(out.getvalue())),
                         said(mc.what_if_versus(self.repo_path, None, [[m0], [own]], restore=True, assume=[pk2])))
        self.assertEqual(refs(), before, "no ref moves")

    def test_158_a_quorum_is_supposed_by_several_keys(self) -> None:
        """Under admission 2 of 3 one key's hypothesis invalidates nothing; `--assume` given for two keys supposes the
        quorum, and what-if and `--versus` say what falls. `--restore` gives each key only its own replacements."""
        mc = self._minds_chain()
        sks = [b"\x07" * 32, b"\x08" * 32, b"\x09" * 32]
        pks = [V.ed25519_pubkey(x) for x in sks]
        mc.init(self.repo_path, sks[0])
        mc.join(self.repo_path, sks[0], pks[1], "second")
        mc.join(self.repo_path, sks[0], pks[2], "third")
        mc.set_threshold(self.repo_path, sks[0], 2)
        _, r = mc.release(self.repo_path, sks[0], "a" * 40, ["lake build OK"])
        for sk, who in ((sks[1], "second"), (sks[2], "third")):
            mc.verify_release(self.repo_path, sk, r["decision"], who, checks=lambda *a, **kw: (["lake build OK"], True))
        repo = V.GitVarsRepo(self.repo_path)
        lens = repo.lens("minds")
        self.assertTrue(lens["settled"][r["decision"]])
        named = {V.parse_utf8(lens["atoms"][c.h_slot_name]): cid for cid, c in lens["cells"].items()}
        tag = "minds/release/" + "a" * 12
        own, second, third = (named[f"{tag}{x}/check/00"] for x in ("", "/second/attested", "/third/attested"))
        tip = repo.ref_commit("minds")
        lost = lambda out: {x["name"]: x["after"] for x in out["lost"]}  # noqa: E731

        for pk in pks:
            self.assertEqual(mc.what_if(self.repo_path, None, [own], assume=[pk])["lost"], [], "one key of the two needed")
        both = mc.what_if(self.repo_path, None, [own], assume=pks[:2])
        self.assertEqual(lost(both).get(tag, {}).get("stale"), True, "two keys are the quorum")
        self.assertEqual(both["context"]["mode"], "assumed")
        self.assertEqual(sorted(k for _, k in both["context"]["seals"]), sorted(k.hex() for k in pks[:2]))
        back = mc.what_if(self.repo_path, None, [own], assume=pks[1::-1])
        self.assertEqual(back["transcript"], both["transcript"], "the order of the keys is no part of the question")

        # one member's check: the release is held by the other two; two members' checks: it loses Settled
        doc = mc.what_if_versus(self.repo_path, None, [[second], [second, third]], assume=pks[1:])
        self.assertEqual([x["name"] for x in doc["shared"]].count(f"{tag}/second/attested"), 1)
        under = {x["name"]: x["under"] for x in doc["differing"]}
        self.assertEqual([x["outcome"] for x in under[tag]], ["held", "lost"])
        self.assertEqual(under[tag][0]["endorsements"], {"threshold": 2, "before": 3, "after": 2})
        self.assertEqual(under[tag][1]["after"], {"settled": False})

        # restored: each supposed key runs its own check again, and lends its seal to no other member's verdict
        full = mc.what_if(self.repo_path, None, [second, third], restore=True, assume=pks[1:])
        self.assertIn(tag, {x["name"] for x in full["held"]})
        self.assertNotIn("endorsements", next(x for x in full["held"] if x["name"] == tag), "three before, three after")
        part = mc.what_if(self.repo_path, None, [second, third], restore=True, assume=pks[:2])
        row = next(x for x in part["held"] if x["name"] == tag)
        self.assertEqual(row["endorsements"], {"threshold": 2, "before": 3, "after": 2}, "the third is not restored")
        alone = mc.what_if(self.repo_path, None, [second], restore=True, assume=pks[1:])
        cell = {c: [k for t, k in alone["context"]["seals"] if t == c] for c in alone["hypothesis"]}
        self.assertEqual(sorted(len(v) for v in cell.values()), [1, 1, 2], "both seal the invalidation, one its own again")
        self.assertEqual({v[0] for v in cell.values() if len(v) == 1}, {pks[1].hex()})

        a, b = pks[0].hex(), pks[1].hex()
        self.assertEqual(self._answer(mc.what_if_args, self.repo_path, ["--assume", a, own.hex(), "--assume", b]),
                         ([own], None, pks[:2]))
        self.assertEqual(self._answer(mc.what_if_versus_args, self.repo_path,
                                      [own.hex(), "--assume", a, "--versus", second.hex(), "--assume", b]),
                         ([[own], [second]], None, pks[:2]))
        with self.assertRaisesRegex(V.VarsError, "needs a public key"):
            mc.what_if_args(self.repo_path, [own.hex(), "--assume", a, "--assume"])
        with self.assertRaisesRegex(V.VarsError, "assumed twice"):
            mc.what_if(self.repo_path, None, [own], assume=[pks[0], pks[0]])
        self.assertEqual(repo.ref_commit("minds"), tip, "no ref moves")

    def test_159_power_names_a_key_that_only_accepts_and_no_stranger_moves_it(self) -> None:
        """A key of the acceptance policy alone files acceptances (§3 check 3), so one of its own takes the acceptance a
        decision rests on, and the decision with it: the table names it. What a key of no roster writes, an edge into the
        decision or a verdict on it, changes no word of the table. A foreign cell that a key of the roster, now or
        earlier, has sealed, or that this scope accepts, is no stranger's: then the table is not exact."""
        import test_vars1_props as P
        n = 0
        for rules in (V.H_LENS_KERNEL, V.H_LENS_KERNEL_V2):
            for kind in ("invalidates", "retires", "supersedes"):
                n += 1
                scope, at, put = f"only-acc{n}", dict(V.STD_SCHEMA_ATOMS), SmallChain.put
                at[rules] = V.RULES_ATOMS[rules]
                text = lambda s: put(at, V.atom_utf8(s))
                pol = lambda *ks: put(at, V.atom_pol1(1, put(at, V.atom_hvec(sorted(PK[k] for k in ks)))))
                s = V.Cell(V.H_SCHEMA["scope"], text(f"{scope}/SCOPE"), text(scope), slots=(pol("a", "b"), pol("p"), rules))
                self.repo.admit_and_advance(scope, self.repo.build_candidate_commit(
                    scope, at, [*V.STD_SCHEMAS.values(), s], [V.Seal.sign(SK["a"], s.id, s.id)]), expected_old=None)
                ch = SmallChain.attach(self.repo, scope, s.id)

                def go(cells, seals):  # seals: (key, cell, the scope it is sealed under)
                    cand = self.repo.build_candidate_commit(
                        scope, at, cells, [V.Seal.sign(SK[k], c.id, x.id) for k, c, x in seals], parent_commit=ch.tip)
                    self.repo.admit_and_advance(scope, cand, expected_old=ch.tip)

                table = lambda: {k: v for k, v in self.repo.power(scope, d.id).items() if k != "tip"}
                peer = V.Cell(V.H_SCHEMA["scope"], text("peerB/SCOPE"), text("peerB"), slots=(pol("q", "b"), pol("q"), rules))
                fact = V.Cell(V.H_SCHEMA["axiom"], text("peerB/x"), text("a fact"))
                acceptance = lambda name, **kw: V.Cell(V.H_SCHEMA["acceptance"], text(f"{scope}/{name}"), fact.id,
                                                       slots=(text("peerB"), peer.id), **kw)
                acc = acceptance("acc")
                d = ch.decision("d", at, V.H_EMPTY, relies=[acc.id], tier=V.H_OWNER)
                v = ch.verdict("v", at, d.id, V.H_ATTESTED, "va")
                go([peer, fact, acc, d, v], [("q", peer, peer), ("q", fact, peer), ("p", acc, s), ("a", d, s), ("a", v, s)])
                before = table()
                self.assertTrue(before["status"]["settled"] and before["status"]["grounded"] and before["exact"])
                self.assertEqual(before["lose_settled"], sorted([[PK[k].hex()] for k in "abp"]))
                self.assertEqual(sorted(before["grounded"]["lose"]), P.lean_cut_power(self.repo, scope, d.id)["lose"])
                self.assertIn([PK["p"].hex()], before["grounded"]["lose"])

                # a stranger's edge into the decision, and its verdict on it
                edge = V.Cell(V.H_SCHEMA["axiom"], text("peerB/edge"), text("gone"), h_invalidates=put(at, V.atom_hvec([d.id])))
                word = V.Cell(V.H_SCHEMA["verdict"], text("peerB/word"), d.id, h_attests=put(at, V.atom_hvec([d.id])),
                              slots=(V.H_EMPTY, V.H_ATTESTED, text("q")))
                go([edge], [("q", edge, peer)])
                self.assertEqual(table(), before, "an edge nobody here sealed")
                go([word], [("q", word, peer)])
                self.assertEqual(table(), before, "a verdict nobody here sealed")
                if kind == "invalidates":  # b's seal on the stranger's edge: now it waits for an acceptance alone
                    go([], [("b", edge, s)])
                    self.assertFalse(table()["exact"])
                elif kind == "retires":  # the stranger's verdict accepted
                    took = V.Cell(V.H_SCHEMA["acceptance"], text(f"{scope}/took"), word.id, slots=(text("peerB"), peer.id))
                    go([took], [("p", took, s)])
                    self.assertFalse(table()["exact"])
                elif rules == V.H_LENS_KERNEL:  # b rotated out, a key of the peer's as well: its word there could be accepted
                    s2 = V.Cell(V.H_SCHEMA["scope"], text(f"{scope}/SCOPE"), text("without b"), slots=(pol("a"), pol("p"), rules),
                                h_supersedes=put(at, V.atom_hvec([s.id])), h_loss=text("b leaves"))
                    go([s2], [("a", s2, s)])
                    s = s2
                    self.assertTrue(table()["exact"])
                    go([], [("b", word, peer)])
                    self.assertFalse(table()["exact"])

                # p alone, through the gate
                kw = {f"h_{kind}": put(at, V.atom_hvec([acc.id])), "h_loss": text("loss")}
                over = acceptance("acc" if kind == "supersedes" else "acc2", **kw)
                go([over], [("p", over, s)])
                self.assertFalse(ch.lens()["settled"][d.id])

    def test_162_a_state_is_read_as_book_one_reads_it(self) -> None:
        """`vars1.sgs1_term_hash` and sigma-glyph's `sigma_resume.decode_state` read the same bytes: what either refuses the
        other does, by a refusal of its own and no other error, and what both read has one computation and one term. No case
        had ever given the parser a state cut short or running on (2026-12-25)."""
        cid, t = b"c" * 32, b"t" * 32
        leaf = b"L" + t
        head = b"SGS1" + cid
        bad = {"": "not an SGS1 state", "SGS1": "not an SGS1 state", head + leaf[:-1]: "not an SGS1 state",
               b"SGS2" + cid + leaf: "not an SGS1 state", head + b"A" * 33: "truncated SGS1 state",
               head + b"A" + leaf: "truncated SGS1 state", head + b"A" + leaf + leaf[:-1]: "truncated SGS1 leaf",
               head + b"X" + t: "unknown SGS1 tag", head + leaf + b"A": "trailing bytes", head + leaf + leaf: "trailing bytes"}
        for raw, why in bad.items():
            with self.subTest(raw=raw), self.assertRaisesRegex(V.VarsError, why):
                V.sgs1_term_hash(raw.encode() if isinstance(raw, str) else raw)

        def read(fn, *args):
            """What `fn` answers, "refused", or the error it had no business to end in."""
            try:
                return fn(*args)
            except V.VarsError:
                return "refused"
            except Exception as e:  # noqa: BLE001
                return repr(e)
        self.assertEqual({read(V.sgs1_term_hash, x.encode() if isinstance(x, str) else x) for x in bad}, {"refused"})
        self.assertEqual(read(V.sgs1_term_hash, head + leaf), (cid, V.sha256(b"\0\1" + t)))
        for raw, why in ((head, "state size"), (head + leaf + leaf, "trailing bytes")):
            with self.subTest(atom=raw), self.assertRaisesRegex(V.VarsError, why):
                V.validate_atom(raw)
        with unittest.mock.patch.object(V, "MAX_STATE_BYTES", 69):
            self.assertIsNone(read(V.validate_atom, head + leaf))
            with self.assertRaisesRegex(V.VarsError, "state size"):
                V.validate_atom(head + b"A" + leaf + leaf)

        def folded(node):
            """The Book I hash of a term sigma_resume decoded."""
            kind, *rest = node
            if kind == "app":
                return V.sha256(b"\x02\x06" + folded(rest[0]) + folded(rest[1]))
            return rest[0] if kind == "thunk" else V.sha256(bytes([{"lit": 0, "ref": 1, "dis": 0xFF}[kind], 1]) + rest[0])

        rnd = random.Random(162)

        def term(depth):
            if depth == 0 or rnd.random() < 0.3:
                return bytes([rnd.choice(b"LRDT")]) + rnd.randbytes(32)
            return b"A" + term(depth - 1) + term(depth - 1)
        both = 0
        for _ in range(4000):
            raw = b"SGS1" + rnd.randbytes(32) + term(rnd.randrange(4))
            for _ in range(rnd.randrange(3)):
                i = rnd.randrange(len(raw) + 1)
                raw = rnd.choice((raw[:i], raw + rnd.randbytes(rnd.choice((1, 33))), raw[:i] + raw[i + 1:], raw[:36] + b"A" + raw[36:],
                                  raw[:i] + bytes([rnd.choice(b"ALRDTX\0")]) + raw[i + 1:]))
            try:
                theirs = SR.decode_state(raw)
            except SR.InvalidEncoding:
                self.assertEqual(read(V.sgs1_term_hash, raw), "refused", raw.hex())
                continue
            both += 1
            self.assertEqual(read(V.sgs1_term_hash, raw), (bytes.fromhex(theirs[0]), folded(theirs[1])), raw.hex())
        self.assertGreater(both, 1000)
        self.assertLess(both, 3000)

    def test_163_an_environment_holds_no_more_hashes_than_a_vector(self) -> None:
        """65535 hashes make an environment, one more is refused, and one named twice is one (`atom_environment`)."""
        some = [i.to_bytes(32, "big") for i in range(V.MAX_HVEC_LEN + 1)]
        try:
            held = len(json.loads(V.atom_environment([*some[1:], some[1]]))["hashes"])
        except V.VarsError as e:
            held = str(e)
        self.assertEqual(held, V.MAX_HVEC_LEN)
        with self.assertRaisesRegex(V.VarsError, "exceeds 65535"):
            V.atom_environment(some)

    def test_164_a_checkpoint_replays_exactly_where_it_is_what_the_run_leaves(self) -> None:
        """Every checkpoint one can claim of two short runs, one that ends and one that meets a reference nobody holds: each
        credit with the state, spending, peak and actions of the run at every other and each of the three outcomes. The replay
        answers REPLAYED for those the run itself leaves at that credit and refuses the rest, also from a parent checkpoint, whose
        actions are not counted twice. No case had claimed a false outcome before (2026-12-25)."""
        base: dict[bytes, bytes] = {}

        def app(left, right):
            return self._put_atom(base, SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=left, right=right))
        outcomes = {"NORMAL_FORM": V.H_NORMAL_FORM, "PAUSED": V.H_PAUSED, "BLOCKED_REFERENCE": V.H_BLOCKED_REF}
        ends = app(V.H_I, app(V.H_I, app(V.H_I, V.H_K)))
        stops = app(V.H_I, app(V.sha256(b"held by nobody"), V.H_I))

        def replay(cell, atoms, cells=None, **how):
            try:
                return V.verify_checkpoint_replay(cell, atoms, cells or {}, **how)
            except V.VarsError as e:
                return "refused: " + str(e)
            except Exception as e:  # noqa: BLE001
                self.fail(f"an error that is no refusal: {e!r}")
        for term, last in ((ends, "NORMAL_FORM"), (stops, "BLOCKED_REFERENCE")):
            atoms = dict(base)
            env = SR.Environment(list(base), base)
            cid = self._put_atom(atoms, V.atom_computation_root(term, self._put_atom(atoms, V.atom_environment(list(base)))))
            first = SR.start(cid.hex(), term)
            run = {}
            for credit in range(15):
                r = SR.advance(*first, env, additional_credit=credit)
                k = r.checkpoint
                run[credit] = (r.outcome, r.state_bytes, k["spent_total"], k["peak_semantic_size"], k["transition_claim"]["actions"])
            self.assertEqual({x[0] for x in run.values()}, {"PAUSED", last})

            def claim(credit, outcome, state, spent, peak, actions, relies=()):
                num = [self._put_atom(atoms, V.atom_u64(n)) for n in (credit, spent, peak, actions)]
                return V.Cell(V.H_SCHEMA["checkpoint"], self._put_atom(atoms, V.atom_utf8("core/ckpt")), self._put_atom(atoms, state),
                              h_relies=self._hv(atoms, list(relies)) if relies else V.H_EMPTY,
                              slots=(cid, *num[:3], outcomes[outcome], num[3]))
            for credit, true in run.items():
                for said in run.values():
                    for outcome in outcomes:
                        got = replay(claim(credit, outcome, *said[1:]), atoms)
                        self.assertEqual(got == "REPLAYED", (outcome, *said[1:]) == true, (credit, outcome, said[2:], got))
                outcome, state, *numbers = true
                for other in {x[1] for x in run.values()}:  # the numbers of this credit beside another state
                    got = replay(claim(credit, outcome, other, *numbers), atoms)
                    self.assertEqual(got == "REPLAYED", other == state, (credit, got))
                for i in range(3):
                    for by in (-1, 1):
                        off = [n + by * (i == j) for j, n in enumerate(numbers)]
                        if min(off) >= 0:
                            self.assertTrue(replay(claim(credit, outcome, state, *off), atoms).startswith("refused"), (credit, i, by))
                for parent in run.values():
                    before = claim(parent[2], "PAUSED" if parent[0] == "PAUSED" else last, *parent[1:])
                    if replay(before, atoms) != "REPLAYED":  # with the credit it spent, a blocked run still reads PAUSED
                        before = claim(parent[2], "PAUSED", *parent[1:])
                    cells = {before.id: before}
                    spent, peak, actions = numbers
                    whole = replay(claim(credit, outcome, state, spent, peak, actions, [before.id]), atoms, cells)
                    since = replay(claim(credit, outcome, state, spent, peak, max(actions - parent[4], 0), [before.id]), atoms, cells)
                    self.assertEqual(since == "REPLAYED", spent >= parent[2], (credit, parent[2:], since))
                    self.assertEqual(whole == "REPLAYED", parent[2] == 0, (credit, parent[2:], whole))
            # the verifier's own ceiling: at it the replay runs, one below it is not assessed at the gate and refused elsewhere
            spent = run[14][2]
            top = claim(14, last, *run[14][1:])
            self.assertEqual(replay(top, atoms, max_atp=spent), "REPLAYED")
            self.assertEqual(replay(top, atoms, max_atp=spent - 1, gate_mode=True), "NOT_ASSESSED")
            self.assertTrue(replay(top, atoms, max_atp=spent - 1).startswith("refused"))

    def test_165_an_atom_nested_too_deep_is_refused_not_crashed_on(self) -> None:
        """Between the depth an interpreter can write JSON back from and the depth it can read lies a band where an atom was
        read and the comparison with its canonical bytes ended in an error that is no refusal: RecursionError at the gate, which
        promises none, and exit 3 instead of 2 of both offline readers (found 2026-12-25; the JavaScript one needed 20 KB)."""
        depths = [int(500 * 1.12 ** i) for i in range(56)]  # 500 to 250 000: the band lies elsewhere on every host
        def nested(n):
            return b'{"schema":' + b"[" * n + b"]" * n + b"}", b'{"a":' * n + b"1" + b"}" * n
        ended = set()
        for n in depths:
            for raw in nested(n):
                try:
                    V.validate_atom(raw)
                    ended.add("accepted")
                except Exception as e:  # noqa: BLE001
                    ended.add(type(e).__name__)
        self.assertEqual(ended, {"VarsError"})
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        atoms: dict[bytes, bytes] = {}
        proj = self._projection(atoms, "core/projection.c0", c0, [self.pk1], 1)
        self._admit(atoms, [proj], [V.Seal.sign(self.sk1, proj.id, s0.id)], c0)
        bundle = json.loads(json.dumps(V.export_projection(self.repo, "core", proj.id)))
        node = shutil.which("node")
        if node is None:
            self.skipTest("no node on this host")
        js = ("const m = await import(process.argv[1]), { readFile } = await import('node:fs/promises');"
              "const said = []; for (const f of process.argv.slice(2)) said.push((await m.runCommand(['inspect-projection', f], "
              "async (p) => new Uint8Array(await readFile(p)))).code); process.stdout.write(JSON.stringify(said))")
        files = []
        for n in [0, *(d for d in depths if d < 20000)]:
            for raw in nested(n) if n else (None,):
                path = Path(self.tmp.name) / f"deep-{len(files)}.json"
                path.write_text(json.dumps(dict(bundle, atoms=bundle["atoms"] + ([raw.hex()] if raw else []))))
                files.append(str(path))
        # a stack of 400 KB: the band is met while the reader is still interpreted, and spans several depths. On the default
        # one the engine may have compiled it by then, and the band was there in one run and not in the next (CI of #229)
        said = subprocess.run([node, "--stack-size=400", "--input-type=module", "-e", js,
                               (ROOT_DIR / "verify" / "minds_verify.mjs").as_uri(), *files],
                              check=True, capture_output=True, text=True).stdout
        self.assertEqual(json.loads(said), [0] + [2] * (len(files) - 1))

    def test_166_names_and_typed_slots_at_their_bounds(self) -> None:
        """A slot name of 128 characters is one and of 129 is none, a segment may not end in a dot,
        nor a name in a line break (a pattern's `$` lets one through); a u64 or root slot holds
        such an atom, and a policy slot a policy whose keys are held, strong, on the curve and enough for its threshold."""
        def said(fn, *args):
            try:
                return fn(*args)
            except V.VarsError:
                return "refused"
            except Exception as e:  # noqa: BLE001
                return repr(e)
        long = "core/" + "a" * 63 + "/" + "b" * 59
        for name, want in (("core/a", None), (long, None), (long + "b", "refused"), ("core/a.", "refused"), ("core/a./b", "refused"),
                           ("core", "refused"), ("", "refused"), ("core/a b", "refused"), ("core/a.b", None), ("core/a..b", "refused"),
                           ("core/a\n", "refused"), ("core/a.lock\n", "refused"), ("core/a.\n", "refused"), ("core\n/a", "refused")):
            self.assertEqual(said(V.validate_slot_name, name), want, name)
        atoms: dict[bytes, bytes] = {}

        def put(raw):
            return self._put_atom(atoms, raw)

        def policy(threshold, keys):
            return put(V.atom_pol1(threshold, put(V.atom_hvec(keys))))
        two = [self.pk1, self.pk_peer]
        off_curve = next(k for k in (bytes([i]) + bytes(30) + b"\x01" for i in range(2, 60)) if not V.weak_public_key(k)
                         and said(V._ed_dec, k) != V._ed_dec(self.pk1) and "Error" in str(said(V._ed_dec, k)))
        text = put(V.atom_utf8("text"))
        root = put(V.atom_computation_root(V.H_I, put(V.atom_environment([]))))
        for typ, h, want in (("u64", V.H_ZERO, None), ("u64", put(V.atom_u64(7)), None), ("u64", text, "refused"),
                             ("root", root, None), ("root", text, "refused"), ("root", put(V.atom_computation_root(V.H_I, V.H_K)), "refused"),
                             ("pol1", policy(2, two), None), ("pol1", policy(1, two), None), ("pol1", policy(3, two), "refused"),
                             ("pol1", put(V.atom_pol1(1, V.sha256(b"nowhere"))), "refused"), ("pol1", text, "refused"),
                             ("pol1", policy(1, [*two, b"\x01" + bytes(31)]), "refused"), ("pol1", policy(1, [*two, off_curve]), "refused")):
            self.assertEqual(said(V.check_slot_type, h, typ, atoms, {}), want, (typ, h.hex()[:12]))

    def test_167_every_form_the_gate_forbids_beside_the_one_it_takes(self) -> None:
        """Each row is one commit after genesis: a cell in a form §1.2, §2 or §3 forbids, refused by the check that names it, or
        its nearest permitted neighbour, admitted. No case had given the gate these forms before (2026-12-25)."""
        c0, s0, _ = self._bootstrap_genesis("core")
        a: dict[bytes, bytes] = {}

        def put(raw):
            return self._put_atom(a, raw)

        def text(words):
            return put(V.atom_utf8(words))
        ax = self._axiom(a, "core/ax", "a fact")
        d = V.Cell(V.H_SCHEMA["decision"], text("core/d"), text("decided"), slots=(V.H_OWNER, V.H_EMPTY, V.H_EMPTY, V.H_EMPTY))

        def scope(origin, keys, **edges):
            pol = put(V.atom_pol1(1, self._hv(a, sorted(keys))))
            return V.Cell(V.H_SCHEMA["scope"], text(f"{origin}/SCOPE"), text(origin), slots=(pol, pol, V.H_LENS_KERNEL),
                          **{f"h_{k}": self._hv(a, sorted(v)) for k, v in edges.items()},
                          **({"h_loss": text("rotated")} if edges else {}))
        far, near = scope("peerB", [self.pk_peer]), scope("peerC", [self.pk_peer])
        fact = self._axiom(a, "peerB/fact", "theirs")
        root = put(V.atom_computation_root(V.H_K, put(V.atom_environment([]))))
        other = put(V.atom_computation_root(V.H_S, put(V.atom_environment([]))))
        one, zero = put(V.atom_u64(1)), put(V.atom_u64(0))
        _, _, start = SR.start(root.hex(), V.H_K)

        def checkpoint(name, slot0=root, **kw):
            return V.Cell(V.H_SCHEMA["checkpoint"], text(name), put(start), slots=(slot0, zero, zero, one, V.H_NORMAL_FORM, zero), **kw)
        ck = checkpoint("core/ck")

        def verdict(payload, ground=V.H_EMPTY, code=V.H_ATTESTED, **kw):
            return V.Cell(V.H_SCHEMA["verdict"], text("core/v"), payload, slots=(ground, code, text("me")), **kw)

        def accept(origin, scope_cell):
            return V.Cell(V.H_SCHEMA["acceptance"], text("core/takes"), fact.id, slots=(text(origin), scope_cell))

        def said(words):
            return dataclasses.replace(self._axiom(a, "core/ax", "a later fact", supersedes=[ax.id]), h_loss=put(b"UTF8" + words))
        theirs = [(far, self.sk_peer, far.id), (fact, self.sk_peer, far.id)]
        third = [(near, self.sk_peer, near.id)]
        rows = [
            ("an axiom attested", "attests target must be", [ax, self._axiom(a, "core/w", "w", attests=[ax.id])]),
            ("a decision attested", None, [d, self._axiom(a, "core/w", "w", attests=[d.id])]),
            ("a scope relied on", "only be superseded by another scope", [self._axiom(a, "core/w", "w", relies=[s0.id])]),
            ("a scope rotated", None, [scope("core", [self.pk1, self.pk2], supersedes=[s0.id])]),
            ("a scope over another origin's", "scope cell of the same origin",
             [*theirs, scope("core", [self.pk1, self.pk2], supersedes=[s0.id, far.id])]),
            ("a cell for a schema", "not a valid schema cell", [ax, V.Cell(ax.id, text("core/w"), text("w"))]),
            ("nothing for a schema", "not a valid schema cell", [V.Cell(V.sha256(b"no schema"), text("core/w"), text("w"))]),
            ("a slot too many", "arity", [V.Cell(V.H_SCHEMA["axiom"], text("core/w"), text("w"), slots=(zero,))]),
            ("a slot too few", "arity", [dataclasses.replace(d, slots=d.slots[:3])]),
            ("a verdict on words", "H_payload must be in cas/cells", [d, verdict(text("words"), h_attests=self._hv(a, [d.id]))]),
            ("a verdict on a decision", None, [d, verdict(d.id, h_attests=self._hv(a, [d.id]))]),
            ("no words of loss", "H_loss", [ax, said(b"")]),
            ("one letter of loss", None, [ax, said(b"x")]),
            ("the longest loss", None, [ax, said(b"x" * V.MAX_LOSS_BYTES)]),
            ("a longer loss", "H_loss exceeds", [ax, said(b"x" * (V.MAX_LOSS_BYTES + 1))]),
            ("another computation's state", "SGS1 computation_id", [checkpoint("core/ck", other)]),
            ("its own state", None, [ck]),
            ("a checkpoint over a checkpoint", "never H_supersedes",
             [ck, checkpoint("core/ck", h_supersedes=self._hv(a, [ck.id]), h_loss=text("older"))]),
            ("a checkpoint after a checkpoint", None, [ck, checkpoint("core/ck2", h_relies=self._hv(a, [ck.id]))]),
            ("a ground not relied on", "must include it in H_relies",
             [d, ck, verdict(d.id, ck.id, V.H_REPLAYED, h_attests=self._hv(a, [d.id]))]),
            ("a ground relied on", None,
             [d, ck, verdict(d.id, ck.id, V.H_REPLAYED, h_attests=self._hv(a, [d.id]), h_relies=self._hv(a, [ck.id]))]),
            ("a fact taken from who has it not", "source_scope does not match", [*theirs, *third, accept("peerC", far.id)]),
            ("a fact taken as another's, under that one's scope", "source_scope does not match",
             [*theirs, *third, accept("peerC", near.id)]),
            ("a fact taken under a fact", "must reference a foreign schema.scope", [*theirs, accept("peerB", fact.id)]),
            ("a fact taken under another's scope", "origin mismatch", [*theirs, *third, accept("peerB", near.id)]),
            ("a fact taken", None, [*theirs, accept("peerB", far.id)]),
        ]
        genesis = self.repo.ref_commit("core")
        for name, why, cells in rows:
            with self.subTest(name):
                full = [x if isinstance(x, tuple) else (x, self.sk1, s0.id) for x in cells]
                cand = self.repo.build_candidate_commit("core", dict(a), [c for c, _, _ in full],
                                                        [V.Seal.sign(sk, c.id, ctx) for c, sk, ctx in full], parent_commit=c0)
                if why is None:
                    try:
                        self.repo.admit_and_advance("core", cand, expected_old=c0)
                    except V.VarsError as e:
                        self.fail(f"the permitted form was refused: {e}")
                    self.repo._git("update-ref", "refs/vars/heads/core", genesis)
                else:
                    self._gate_refuses(why, "core", cand, c0)

    def test_168_a_computation_settles_only_the_decision_it_answers(self) -> None:
        """Pass 3 (§4.2): a decision that requires a computation is settled by a REPLAYED verdict on a checkpoint of that very
        computation, ended in a normal form, whose term is the expected one. The same verdict on another computation's
        checkpoint, on one that paused at the very term expected, on one that ended elsewhere than the decision expects, or one that says it assessed
        nothing settles none; nor does the true one before a key of the policy endorses it. No case had shown the lens any of
        these but the first (2026-12-25)."""
        c0, s0, _ = self._bootstrap_genesis("core", adm_threshold=1, acc_threshold=1)
        a: dict[bytes, bytes] = {}

        def put(raw):
            return self._put_atom(a, raw)
        node = SG.ser(SG.APPLY, SG.F_LEFT | SG.F_RIGHT, left=V.H_I, right=V.H_K)
        term = put(node)
        env = SR.Environment([term], {term: node})
        envs = put(V.atom_environment([term]))
        long, short = put(V.atom_computation_root(term, envs)), put(V.atom_computation_root(V.H_K, envs))
        outcomes = {"NORMAL_FORM": V.H_NORMAL_FORM, "PAUSED": V.H_PAUSED}

        def checkpoint(name, root, start, credit):
            r = SR.advance(*SR.start(root.hex(), start), env, additional_credit=credit)
            k = r.checkpoint
            return V.Cell(V.H_SCHEMA["checkpoint"], put(V.atom_utf8(name)), put(r.state_bytes), slots=(
                root, *(put(V.atom_u64(n)) for n in (credit, k["spent_total"], k["peak_semantic_size"])), outcomes[r.outcome],
                put(V.atom_u64(k["transition_claim"]["actions"]))))
        ended, paused = checkpoint("core/ended", long, term, 9), checkpoint("core/paused", long, term, 0)
        other = checkpoint("core/other", short, V.H_K, 0)
        self.assertEqual([c.slots[4] for c in (ended, paused, other)], [V.H_NORMAL_FORM, V.H_PAUSED, V.H_NORMAL_FORM])
        self.assertEqual({V.sgs1_term_hash(a[c.h_payload])[1] for c in (ended, other)}, {V.H_K}, "both end in K")
        comp = V.Cell(V.H_SCHEMA["computation"], put(V.atom_utf8("core/comp")), long)
        by = {"its own": (ended, V.H_K, V.H_REPLAYED), "another's": (other, V.H_K, V.H_REPLAYED), "paused": (paused, term, V.H_REPLAYED),
              "ended elsewhere": (ended, V.H_S, V.H_REPLAYED), "nothing assessed": (ended, V.H_K, V.H_NOT_ASSESSED),
              "not of the policy": (ended, V.H_K, V.H_REPLAYED)}
        ds, vs, only_bob = {}, {}, put(V.atom_pol1(1, self._hv(a, [self.pk2])))
        for n, (name, (ground, expected, code)) in enumerate(by.items()):
            ds[name] = V.Cell(V.H_SCHEMA["decision"], put(V.atom_utf8(f"core/d{n}")), put(V.atom_utf8(name)), h_relies=self._hv(a, [comp.id]),
                              slots=(V.H_OWNER, long, expected, only_bob if name == "not of the policy" else V.H_EMPTY))
            vs[name] = V.Cell(V.H_SCHEMA["verdict"], put(V.atom_utf8(f"core/v{n}")), ds[name].id, h_attests=self._hv(a, [ds[name].id]),
                              h_relies=self._hv(a, [ground.id]), slots=(ground.id, code, put(V.atom_utf8("replayer"))))
        cells = [comp, ended, paused, other, *ds.values(), *vs.values()]
        c1 = self._admit(a, cells, [V.Seal.sign(self.sk1, c.id, s0.id) for c in cells], c0)
        settled = lambda: {name for name, d in ds.items() if self.repo.lens("core")["settled"][d.id]}  # noqa: E731
        self.assertEqual(settled(), {"its own"})
        self._admit({}, [], [V.Seal.sign(self.sk2, vs["not of the policy"].id, s0.id)], c1)
        self.assertEqual(settled(), {"its own", "not of the policy"})

    def test_169_the_power_table_reads_every_kind_of_ground_and_an_edge_that_waits(self) -> None:
        """`power` asks each ground for its own policy (§4.1): a question's evaluator policy or, without one, the admission
        quorum; an owner decision's admission quorum and never its author. An edge already filed and short of seals falls to a
        coalition whose seals complete it, and an ATTESTED verdict's `invalidates` edge never falls to anyone. As in test_106
        the oracle is a search: every coalition, every move of one commit, through the gate."""
        names = ("a", "b", "c")
        def notice(ch, at, name, kind, u):
            if kind == "supersedes":
                for h in (u.h_slot_name, u.h_payload, *u.slots):
                    if ch.has_atom(h):
                        at[h] = ch.repo_atom(h)
                return V.Cell(u.h_schema, u.h_slot_name, u.h_payload, h_supersedes=ch.put(at, V.atom_hvec([u.id])),
                              h_loss=ch.put(at, V.atom_utf8(name)), slots=u.slots)
            x = ch.axiom(name, at)
            loss = {} if kind == "invalidates" else {"h_loss": ch.put(at, V.atom_utf8("gone"))}
            return V.Cell(x.h_schema, x.h_slot_name, x.h_payload, **{f"h_{kind}": ch.put(at, V.atom_hvec([u.id]))}, **loss)
        # a alone files the ground; c alone files the edge that waits
        rows = {"question, own policy": ("own", None, "a c"), "question, no policy": ("none", None, "a bc"),
                "owner decision": ("owner", None, "ab ac bc"), "a waiting edge": ("none", "invalidates", "a b"),
                "a waiting retirement": ("owner", "retires", "a b"), "an attested verdict's edge": ("none", "attested", "a bc")}
        for n, (row, (ground, waits, least)) in enumerate(rows.items()):
            ch = self._small(f"k{n}", adm=2, acc=1)
            at: dict[bytes, bytes] = {}
            if ground == "owner":
                g = ch.decision("g", at, ch.policy(at, 1, names), tier=V.H_OWNER)
            else:
                g = V.Cell(V.H_SCHEMA["question"], ch.put(at, V.atom_utf8(f"{ch.scope}/g")), ch.put(at, V.atom_utf8("which?")),
                           slots=(V.H_SCHEMA["axiom"], ch.policy(at, 1, ["c"]) if ground == "own" else V.H_EMPTY))
            d = ch.decision("d", at, ch.policy(at, 2, names), relies=[g.id], tier=V.H_OWNER)
            ch.commit(at, [g, d], [("a", g), ("a", d)])
            filed = []
            if waits:
                at = {}
                if waits == "attested":
                    v = ch.verdict("w", at, d.id, V.H_ATTESTED, "w")
                    w = V.Cell(v.h_schema, v.h_slot_name, v.h_payload, h_attests=v.h_attests, slots=v.slots,
                               h_invalidates=ch.put(at, V.atom_hvec([g.id])))
                else:
                    w = notice(ch, at, "w", waits, g)
                ch.commit(at, [w], [("c", w)])
                filed = [w]
            self.assertTrue(ch.lens()["active"][g.id], row)
            table, tip, won = ch.repo.power(ch.scope, d.id), ch.tip, []
            for co in (c for k in (1, 2) for c in combinations(names, k)):
                hit = False
                for new in [(kind, u) for kind in ("invalidates", "retires", "supersedes") for u in (g, d)] + filed:
                    if hit:
                        break
                    at = {}
                    x = new if isinstance(new, V.Cell) else notice(ch, at, "n", *new)
                    have = {s.actor_pubkey for s in ch.repo.read_cas_tree(tip)[2].values() if s.h_target == x.id}
                    seals = [V.Seal.sign(SK[m], x.id, ch.s.id) for m in co if PK[m] not in have]
                    try:
                        cand = ch.repo.build_candidate_commit(ch.scope, at, [] if x in filed else [x], seals, parent_commit=tip)
                        ch.repo._check_commit(ch.scope, cand, tip)
                    except V.VarsError:
                        continue
                    now = ch.repo.lens(ch.scope, at=cand)
                    hit |= not now["active"][d.id] or now["stale"][d.id]
                if hit:
                    won.append(co)
            said = [co for k in (1, 2) for co in combinations(names, k)
                    if any(set(r) <= {PK[m].hex() for m in co} for r in table["lose_live"])]
            self.assertEqual((row, said), (row, won))
            named = {PK[m].hex(): m for m in names}
            self.assertEqual((row, sorted("".join(sorted(named[k] for k in r)) for r in table["lose_live"])), (row, least.split()))

    def test_170_a_reader_names_what_it_cannot_read(self) -> None:
        """A scope with no chain, a history that is no single line, an object Git does not hold or that is no blob, an export of
        a cell of another kind, and a roster past what `power` enumerates: each is a VarsError that says which, never a crash
        or an empty answer."""
        ch = self._small("rd")
        at: dict[bytes, bytes] = {}
        ax = ch.axiom("ax", at)
        d = ch.decision("d", at, ch.policy(at, 1, ["a"]))
        ch.commit(at, [ax, d], [("a", ax), ("a", d)])
        none = "0" * 40
        no_ref = "no ref refs/vars/heads/nowhere"
        tree = self.repo._git("rev-parse", f"{ch.tip}^{{tree}}").decode().strip()
        root = self.repo.commit_chain(ch.tip)[0]

        def commit(*parents):
            return self.repo._git("-c", "user.name=t", "-c", "user.email=t@t", "commit-tree", tree, "-m", "x",
                                  *(f for p in parents for f in ("-p", p))).decode().strip()
        merge, shortcut = commit(ch.tip, commit(root)), commit(ch.tip, root)
        rows = [
            (lambda: self.repo.lens("nowhere"), no_ref),
            (lambda: self.repo.what_if("nowhere", {}, [], []), no_ref),
            (lambda: V.lag(self.repo, "nowhere", self.repo, ch.scope), "two chains that exist"),
            (lambda: V.lag(self.repo, ch.scope, self.repo, "nowhere"), "two chains that exist"),
            (lambda: self.repo.commit_chain(merge), "does not continue a single-parent chain"),
            (lambda: self.repo.commit_chain(shortcut), "does not continue a single-parent chain"),
            (lambda: self.repo._read_blobs([none]), f"git object {none} is missing or not a blob"),
            (lambda: self.repo._read_blobs([tree]), f"git object {tree} is missing or not a blob"),
            (lambda: V.export_projection(self.repo, ch.scope, ax.id), "not a projection cell of this scope"),
            (lambda: V.export_projection(self.repo, ch.scope, b"\x01" * 32), "not a projection cell of this scope"),
            (lambda: V.export_attestation(self.repo, ch.scope, ax.id), "not a contract or decision cell of this scope"),
            (lambda: V.export_attestation(self.repo, ch.scope, b"\x01" * 32), "not a contract or decision cell of this scope"),
            (lambda: V.export_attestation(self.repo, ch.scope, d.id, ax.id), "not a projection cell of this scope"),
            (lambda: V.export_attestation(self.repo, ch.scope, d.id, b"\x01" * 32), "not a projection cell of this scope")]
        # thirteen keys, any one of which admits: `power` would enumerate 8191 coalitions
        keys = [bytes([n]) * 32 for n in range(101, 114)]
        pks = [V.ed25519_pubkey(k) for k in keys]
        for n, size in (("big", 13), ("fits", 12)):
            _, s = self._genesis(pks[:size], 1, pks[:size], 1, [keys[0]], scope=n)
            a2: dict[bytes, bytes] = {}
            for text in ("provisional", "d", f"{n}/d"):
                self._put_atom(a2, V.atom_utf8(text))
            e = V.Cell(V.H_SCHEMA["decision"], V.sha256(V.atom_utf8(f"{n}/d")), V.sha256(V.atom_utf8("d")),
                       slots=(V.H_PROVISIONAL, V.H_EMPTY, V.H_EMPTY, self._pol(a2, 1, pks[:1])))
            tip = self.repo.ref_commit(n)
            c = self.repo.build_candidate_commit(n, a2, [e], [V.Seal.sign(keys[0], e.id, s.id)], parent_commit=tip)
            self.repo.admit_and_advance(n, c, expected_old=tip)
            if size == 13:
                rows.append((lambda e=e: self.repo.power("big", e.id), "a roster of at most 12 keys"))
            else:
                self.assertEqual(self._answer(lambda: self.repo.power("fits", e.id)["lose_live"]), [[pks[0].hex()]])
        for i, (fn, want) in enumerate(rows):
            with self.subTest(i):
                try:
                    said = repr(fn())
                except Exception as e:                                                          # noqa: BLE001
                    said = f"{type(e).__name__}: {e}"
                self.assertRegex(said, f"^VarsError: .*{re.escape(want)}")

    def test_171_both_readers_refuse_the_same_first_commits(self) -> None:
        """A chain begins with exactly one scope cell of its own, with empty eviction slots, sealed by its admission quorum,
        under policies whose keys are keys and reach their thresholds. Each broken first commit is put to the gate and to the
        fold alone, whose answer names its own reason beside the rules kernel's code."""
        weak = b"\x01" + b"\x00" * 31                    # the identity: a point of small order
        three = [self.pk1, self.pk2]

        def first(name, scopes=1, seals=(self.sk1, self.sk2), adm=(2, three), acc=(1, three), ctx=None, **slots):
            atoms = dict(V.STD_SCHEMA_ATOMS)
            loss = {"h_loss": self._put_atom(atoms, V.atom_utf8("lost"))} if slots and "h_invalidates" not in slots else {}
            edges = {k: self._hv(atoms, [V.H_SCHEMA["axiom"]]) for k in slots if k != "h_loss"}
            made = [V.Cell(V.H_SCHEMA["scope"], self._put_atom(atoms, V.atom_utf8(f"{name}/{'SCOPE' if n == 0 else 'OTHER'}")),
                           self._put_atom(atoms, V.atom_utf8(name)),
                           slots=(self._pol(atoms, *adm), self._pol(atoms, *acc), V.H_LENS_KERNEL), **edges, **loss) for n in range(scopes)]
            cells = made or [V.Cell(V.H_SCHEMA["axiom"], self._put_atom(atoms, V.atom_utf8(f"{name}/ax")), self._put_atom(atoms, V.atom_utf8("ax")))]
            signed = [V.Seal.sign(k, c.id, ctx or c.id) for c in cells for k in seals]
            return self.repo.build_candidate_commit(name, atoms, [*V.STD_SCHEMAS.values(), *cells], signed, parent_commit=None)
        one, empty, quorum = "exactly one local schema.scope cell", "empty eviction slots", "lacks admission quorum seals"
        rows = [("ok", {}, None), ("none", {"scopes": 0}, one), ("two", {"scopes": 2}, one),
                ("sup", {"h_supersedes": 1}, empty), ("ret", {"h_retires": 1}, empty), ("inv", {"h_invalidates": 1}, empty),
                ("loss", {"h_loss": 1}, empty), ("short", {"seals": (self.sk1,)}, quorum), ("unsealed", {"seals": ()}, quorum),
                ("stranger", {"seals": (self.sk1, SK["c"])}, quorum), ("ctx", {"ctx": V.H_SCHEMA["scope"]}, quorum),
                ("high", {"adm": (3, three)}, "threshold exceeds pubkey count"), ("high-acc", {"acc": (3, three)}, "threshold exceeds pubkey count"),
                ("weak", {"adm": (1, [self.pk1, weak])}, "weak or non-canonical"), ("weak-acc", {"acc": (1, [self.pk1, weak])}, "weak or non-canonical")]
        for name, kw, want in rows:
            with self.subTest(name):
                try:
                    c = first(name, **kw)
                except V.VarsError as e:
                    self.fail(f"the commit could not even be built: {e}")
                gate, host = (self._refusal(fn) for fn in (lambda: self.repo.admit_and_advance(name, c, expected_old=None),
                                                           lambda: self.repo._evaluate_commit_chain(name, [c])))
                self.assertEqual((gate is None, host is None), (want is None, want is None))
                if want:
                    self.assertRegex(host, rf"^VarsError: .*{want}.*\[rules kernel E-")

    def test_173_no_test_asks_a_lean_program_of_other_sources(self) -> None:
        """A built Lean program answers by the sources it was built from. tools/lean_bin.py gives one to a test only when
        `lake` holds it current: not one that is absent, nor one built before a source changed (vars1exec of 24
        December answered test 159 by the model as it was before the 25th). Three trees share one build here; one has a
        source changed after it, and one another program put in its place, beside the trace of the build."""
        sys.path.insert(0, str(ROOT_DIR / "tools"))
        from lean_bin import current
        proofs = ROOT_DIR / "proofs"
        built = proofs / ".lake" / "build" / "bin" / "vars1exec"
        if not built.exists() or shutil.which("lake") is None:
            if os.environ.get("MINDS_REQUIRE_LEAN") == "1":
                self.fail("vars1exec or lake is not here, and MINDS_REQUIRE_LEAN=1 requires them")
            self.skipTest("vars1exec or lake is not here")
        self.assertEqual(current(built), built)
        trees = [Path(self.tmp.name) / n / "proofs" for n in ("same", "changed", "swapped")]
        for tree in trees:
            shutil.copytree(proofs, tree, ignore=shutil.ignore_patterns(".lake"))
            shutil.copytree(proofs / ".lake", tree / ".lake")      # a link in it becomes what it names: nothing written here reaches a build that is shared
        with (trees[1] / "Vars1" / "Exec.lean").open("a") as f:
            f.write("\n-- a word more\n")
        same, changed, swapped = [t / ".lake" / "build" / "bin" / "vars1exec" for t in trees]
        self.assertEqual(current(same), same)
        swapped.chmod(0o755)
        swapped.write_bytes(swapped.read_bytes() + b"\n")          # a program of its own making: no other need be built
        with self.assertRaisesRegex(RuntimeError, "not the program its build made"):
            current(swapped)
        with self.assertRaisesRegex(RuntimeError, "built from other sources"):
            current(changed)
        with unittest.mock.patch("lean_bin.shutil.which", return_value=None):    # no lake to ask: what is there is taken
            current.cache_clear()
            self.assertEqual(current(changed), changed)
            with self.assertRaises(RuntimeError):
                current(same.with_name("vars1none"))
        current.cache_clear()

    def test_172_both_verifiers_refuse_a_cell_of_another_arity(self) -> None:
        """A slot is read by its position, so a cell of a standard schema with fewer slots or more is refused as it is read
        from a bundle, and a frame is about a cell that has a policy slot. Neither verifier crashes and neither reads on."""
        import importlib.util
        import minds_verify as MV
        spec = importlib.util.spec_from_file_location("verify_worlds", ROOT_DIR / "tools" / "verify_worlds.py")
        W = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(W)
        self.assertIsNotNone(shutil.which("node"), "the JavaScript verifier is asked under Node")
        rec, made = W.recorder(), W.misshapen()
        self.assertEqual(len(made), 7)
        for name, fn, (b,) in made:
            want = "the revindex frame's decision is not a contract, decision or question" if "frame" in name else "cell arity does not match schema arity"
            self.assertEqual(self._refusal(lambda: getattr(MV, fn)(b)), f"VarsError: {want}", name)
            rec.call(fn, (b,), [], (), name)
        said = W.ask(rec)
        self.assertEqual((said["answered"], said["differences"]), (7, 0), json.dumps(said["first"], indent=1)[:3000])

    @staticmethod
    def _refusal(fn):
        """None, or the exception `fn` raises as text: a crash is told from a refusal by its name."""
        try:
            fn()
        except Exception as e:                                                                    # noqa: BLE001
            return f"{type(e).__name__}: {e}"
        return None

    @staticmethod
    def _answer(fn, *args):
        try:
            return fn(*args)
        except (ValueError, KeyError, TypeError, AttributeError) as e:      # VarsError is a ValueError
            return str(e)

    @staticmethod
    def _refutes(MV, b) -> bool:
        try:
            return MV.judge_portable(b)["refuted"]
        except (MV.VarsError, ValueError, KeyError, TypeError):
            return False


_THESES = str(Path(__file__).resolve().parent / "experiments" / "theses")
if _THESES not in sys.path:
    sys.path.insert(0, _THESES)
_SPORES = str(Path(__file__).resolve().parent / "experiments" / "spores")
if _SPORES not in sys.path:
    sys.path.append(_SPORES)
_WITNESS = str(Path(__file__).resolve().parent / "experiments" / "witness")
if _WITNESS not in sys.path:
    sys.path.append(_WITNESS)
from test_living_projection import LivingProjectionTests  # noqa: E402, F401
from test_spore import TestSpores  # noqa: E402, F401
from test_spore_harness import TestSporeHarness  # noqa: E402, F401
from test_coalition import TestCoalition  # noqa: E402, F401
from test_identity import TestIdentity  # noqa: E402, F401
from test_trajectory import TestTrajectory  # noqa: E402, F401
from test_compatibility import TestCompatibility  # noqa: E402, F401

if __name__ == "__main__":
    unittest.main(verbosity=2)
