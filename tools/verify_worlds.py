#!/usr/bin/env python3
"""Random worlds for the two offline verifiers: signed bundles nobody's chain made, that both must read alike.

The verifiers check digests, seals and what an input says; whoever signs an input chooses its bytes. So a bundle can be
built here whole, with no kernel and no repository: a history of cells drawn at random, an output drawn at random, every
hash and seal real. KINDS names what a seed can be asked for:

    attestation   verify_attestation (Pass 3 and Grounded at the tip, withdrawals after it)
    history       compare_projections of two tips of one history, or of one that departs from it in one fact
    input         parse_kernel_input of an input with one number moved to, or beside, its bound
    frame         verify_frame_attestation of a frame of a small store, with its reverse index
    fraud         judge_portable of a leaf that lies, or does not, about one git object
    damaged       one of these bundles with a member at any depth dropped, replaced, doubled, cut or turned around, taken from
                  another place of it, or, of a cell, with another schema or a slot more or fewer

    .venv/bin/python tools/verify_worlds.py compare FIRST COUNT   # ask both verifiers; any difference is a defect

`compare` is the search, and it also asks that two histories stand alike whichever is named first; what is kept is SEEDS: the worlds that a small change of verify/minds_verify.mjs answers
otherwise and no other vector does. tools/verify_vectors.py export puts them into verify/vectors.json."""
from __future__ import annotations

import copy
import functools
import hashlib
import json
import random
import struct
import subprocess
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verify")]
import minds_verify as MV  # noqa: E402

E = MV.H_EMPTY
S = MV.H_SCHEMA
SKS = sorted((bytes([i]) * 32 for i in range(1, 5)), key=lambda sk: MV.ed25519_pubkey(sk))
PKS = [MV.ed25519_pubkey(sk) for sk in SKS]
WEAK = bytes([1]) + bytes(31)            # the identity: anyone can seal as it
RULES = list(MV.KNOWN_RULES)
BIG = [2**53 - 1, 2**53, 2**53 + 1, 2**63, 2**64 + 1]
WRAPS = [2**31, 2**32, 2**33, 2**64]      # a size this much larger reads as the true one where numbers are cut to 32 or 64 bits
ENV = {"schema": "sigma-resume.environment@draft-1", "hashes": ["00" * 32, "11" * 32]}
ROOTED = {"schema": "sigma-resume.root@draft-1", "runtime_semantics_id": "r", "cost_model_id": "c", "input_term_hash": "00" * 32, "environment_id": "11" * 32}


def canon(doc) -> bytes:
    return json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()


ODD_ATOMS = [b"", b"UTF", b"UTF8", b"UTF8a\0b", b"UTF8a\rb", b"UTF8 a", b"UTF8\ta", b"UTF8a\n", b"UTF8a ", b"UTF8a b", b"UTF8\xff", b"UTF8\xc3\xa9",
             b"UTF8\xc0\xaf", b"UTF8\xed\xa0\x80", b"UTF8\xe2\x82", b"UTF8\xf0\x9f\x98\x80", b"UTF8\xf4\x90\x80\x80",
             b"U64\0" + (2**53 - 1).to_bytes(8, "big"), b"U64\0" + (2**53).to_bytes(8, "big"), b"U64\0" + bytes(7), b"U64\0" + bytes(9), b"U64\1" + bytes(8),
             b"HVEC", b"HVEC" + b"\2" * 32 + b"\1" * 32, b"HVEC" + bytes(31), b"HVEX", b"POL1" + b"\0\0" + bytes(32), b"POL1\0\1" + bytes(31), b"POL1\0\1" + bytes(32),
             b"SGS1x", b"\0x", b"\1x", b"\2x", b"\3x", b"\xffx", b"\0asm\1\0\0\0", b"\0asm\1\0\0\1", b"KIN1", b"KIN1\0", b"{", b"{}", b"{} ", b'{"a": 1}', b"[1]",
             canon(ENV), canon(dict(ENV, hashes=[])), canon(dict(ENV, hashes=ENV["hashes"][::-1])), canon(dict(ENV, hashes=ENV["hashes"][:1] * 2)),
             canon(dict(ENV, hashes=["0" * 63])), canon(dict(ENV, hashes=["A" * 64])), canon(dict(ENV, hashes={})), canon(dict(ENV, more=1)), canon(dict(ENV, hashes=[1])),
             canon({"schema": ENV["schema"]}), canon({"schema": "another"}), canon({"schema": 1}), canon(ROOTED), canon(dict(ROOTED, more=1)),
             canon({k: v for k, v in ROOTED.items() if k != "cost_model_id"}), canon(dict(ROOTED, cost_model_id="")), canon(dict(ROOTED, cost_model_id=1)),
             canon(dict(ROOTED, runtime_semantics_id="")), canon(dict(ROOTED, input_term_hash="zz")), canon(dict(ROOTED, environment_id=None)),
             canon(dict(ROOTED, cost_model_id="\u00e9"))]
SEEDS: dict = {
    "fraud": (26, 46, 57, 59, 70, 104, 105, 115, 127, 157, 159, 162, 179, 193, 209, 224, 248, 259, 263, 270),
    "attestation": (23, 37, 42, 60, 82, 94, 103, 112, 114, 129, 131, 143, 150, 173, 175, 177, 186, 217, 224, 248, 254, 267, 273, 276, 285, 308, 309,
                    347, 349, 363, 366, 367, 369, 382, 395),
    "frame": (5, 7, 13, 39, 64, 65, 72, 85, 99, 124, 129, 130, 183, 193, 194, 226, 243, 313, 318, 354, 361, 379, 402, 406),
    "history": (61, 337, 350, 399, 411),
    "input": (63, 64, 94, 110),
    # chosen by the Python file: worlds in which one of its statements or conditions, taken out, changes the answer
    "damaged": (82, 163, 265, 288, 307, 326, 331, 346, 369, 471, 477, 514, 528, 569, 591, 696, 764, 769, 795, 
                836, 862, 867, 935, 941, 949, 1046, 1107, 1139, 1147, 1193),
}


@functools.lru_cache(maxsize=None)
def seal(k: int, target: bytes, ctx: bytes):
    return MV.Seal.sign(SKS[k], target, ctx)


class World:
    def __init__(self, seed) -> None:
        self.r = random.Random(repr(seed))
        self.atoms: dict = {}
        self.cells: list = []       # (cell, origin, birth, edges)
        self.sparse = 0.12          # how much relies on what
        self.broken = 0.0           # how many rosters are none
        self.seals: list = []       # (cell index, context index, key, commit)
        self.pols: dict = {}        # id -> (threshold, key indices)
        self.commits = 0

    def p(self, x: float) -> bool:
        return self.r.random() < x

    def pick(self, xs):
        xs = list(xs)
        return xs[int(self.r.random() * len(xs))]

    def some(self, xs, x=0.5) -> list:
        return [y for y in xs if self.p(x)]

    def atom(self, raw: bytes) -> bytes:
        self.atoms[MV.sha256(raw)] = raw
        return MV.sha256(raw)

    def text(self, t: str) -> bytes:
        return self.atom(MV.atom_utf8(t))

    def hvec(self, ids) -> bytes:
        ids = list(ids)
        return self.atom(MV.atom_hvec(ids)) if ids else E

    def policy(self) -> bytes:
        ks = self.some(range(4), 0.6) or [self.pick(range(4))]
        thr = 1 + int(self.r.random() * len(ks))
        keys = [PKS[k] for k in ks]
        odd = self.pick(["weak", "weak alone", "over", "twice", "turned", "ragged"]) if self.p(self.broken) else ""
        if odd == "over":
            thr = len(ks) + 1
        keys = {"weak": sorted(keys + [WEAK]), "weak alone": [WEAK], "twice": sorted(keys + keys[:1]), "turned": [*keys[::-1], *keys[:len(keys) == 1]]}.get(odd, keys)
        h = self.atom(MV.atom_pol1(thr, self.atom(b"HVEC" + b"".join(keys) + b"x" * (odd == "ragged"))))
        self.pols[h] = (thr, ks)
        return h

    def id(self, i: int) -> bytes:
        return self.cells[i][0].id

    def of(self, *names) -> list:
        return [i for i, c in enumerate(self.cells) if c[0].h_schema in [S[n] for n in names]]

    def add(self, schema: bytes, payload: bytes, slots=(), origin=0, **edges) -> int:
        named = {k: sorted(set(edges.get(k, []))) for k in ("relies", "attests", "supersedes", "retires", "invalidates")}
        loss = self.text("lost") if named["supersedes"] or named["retires"] else E
        cell = MV.Cell(schema, self.text(("far" if self.p(0.02) else "main") + f"/n{len(self.cells)}"), payload, *(self.hvec(self.id(x) for x in named[k]) for k in named),
                       loss, tuple(slots))
        self.cells.append((cell, origin, self.commits, [named[k] for k in named]))
        if self.p(0.6):
            self.commits += 1
        return len(self.cells) - 1

    def scope(self, before=None) -> int:
        i = self.add(S["scope"], self.text("scope"), (self.policy(), self.policy(), self.rules),
                     invalidates=[], relies=[], attests=[], supersedes=[] if before is None else [before])
        self.commits = max(self.commits, 1)
        return i

    def fill(self, n: int, rules: bytes) -> None:
        """A history: scopes, cells a tip can judge, verdicts on them, acceptances, and what relies on what."""
        self.rules = rules
        self.scope()
        while len(self.cells) < n:
            have = range(len(self.cells))
            relies = self.some(have, self.sparse)
            origin = 1 if self.p(0.3) else 0
            judged = self.of("decision", "contract", "question")
            what = self.pick(["decision", "decision", "contract", "question", "axiom", "projection", "own", "scope", "computation"]
                             + ["verdict"] * 8 * bool(judged) + ["answer"] * 2 * bool(self.of("question")) + ["acceptance"] * 3)
            pol = E if self.p(0.4) else self.policy() if self.p(0.5) else self.pick(self.pols)
            if what in ("decision", "contract"):
                comp = self.of("computation")
                need = self.id(self.pick(comp)) if comp and self.p(0.4) else E
                self.add(S[what], self.text(f"d{len(self.cells)}"), (self.text("owner"), need, E, pol), origin, relies=relies)
            elif what == "question":
                self.add(S[what], self.text("q"), (self.pick([S["axiom"], S["verdict"], hashlib.sha256(b"own").digest()]), pol), origin, relies=relies)
            elif what == "projection":
                self.add(S[what], self.text("p"), (self.text("tip"), self.rules, E, E, pol), origin, relies=relies)
            elif what == "scope":
                if self.p(0.4):
                    self.scope()
            elif what == "own":
                self.add(MV.H_META_SCHEMA if self.p(0.4) else hashlib.sha256(b"own").digest(), self.text("x"), (), origin, relies=relies,
                         retires=self.some(have, 0.03), invalidates=self.some(have, 0.03))
            elif what == "acceptance":
                self.add(S[what], self.id(self.pick(have)), (self.text("far"), self.id(self.pick(self.of("scope"))) if self.p(0.9) else E),
                         0 if self.p(0.8) else 1, relies=relies)
            elif what == "answer":
                q = self.pick(self.of("question"))
                schema = self.cells[q][0].slots[0]
                self.verdict(q) if schema == S["verdict"] else self.add(schema, self.text("a"), (), origin, attests=[q] if self.p(0.9) else [])
            elif what == "verdict":
                self.verdict(self.pick(judged), relies, origin)
            else:
                self.add(S[what], self.text(what), (), origin, relies=relies)
        self.commits += 1
        scopes = self.of("scope")
        for i, (c, origin, birth, _) in enumerate(self.cells):
            for k in self.some(range(4), 0.55 if c.h_schema in (S["verdict"], S["projection"], S["axiom"]) else 0.2):
                ctx = self.pick(scopes) if self.p(0.9) else self.pick(range(len(self.cells)))
                self.seals.append((i, ctx, k, min(birth + int(self.r.random() * 3), self.commits - 1)))

    def verdict(self, t: int, relies=(), origin=0) -> int:
        code = self.pick([MV.H_ATTESTED] * 5 + [MV.H_VERDICT_INVALID, MV.H_REPLAYED, MV.H_NOT_ASSESSED])
        named = self.id(self.pick(range(len(self.cells)))) if self.p(0.15) else E
        target = self.id(t) if self.p(0.95) else self.id(self.pick(range(len(self.cells))))
        attests = ([t] if self.p(0.9) else []) + self.some(range(len(self.cells)), 0.03)
        return self.add(S["verdict"], target, (named, code, self.text(self.pick(["v1", "v2"]))), origin, relies=relies, attests=attests)

    # -- what a tip's witnesses sign -----------------------------------------------------------------------------------
    def input(self, encoding: str, upto=None, moved=None) -> tuple:
        """(the kernel input at commit count `upto`, the indices it holds in order); `moved` = (n, past): the n-th
        number that has a bound is set to the bound (past) or to the last value within it."""
        n = self.commits if upto is None else upto
        keep = [i for i, c in enumerate(self.cells) if c[2] < n]
        at = {i: j for j, i in enumerate(keep)}
        seals = [s for s in self.seals if s[3] < n and s[0] in at and s[1] in at]
        used = sorted({k for _, ks in self.pols.values() for k in ks} | {s[2] for s in seals})
        key = {k: j for j, k in enumerate(used)}
        bounded: list = []

        def num(v: int, bound: int) -> bytes:
            bounded.append(bound)
            if moved is not None and len(bounded) - 1 == moved[0]:
                v = bound if moved[1] or not bound else bound - 1
            return struct.pack("<I", v)

        out = (struct.pack("<I", MV.KERNEL2_MAGIC) if encoding == "v2" else b"") + struct.pack("<IIII", n, len(keep), len(used), len(self.pols))
        for h, (thr, ks) in sorted(self.pols.items()):
            out += h + struct.pack("<II", thr, len(ks)) + b"".join(num(key[k], len(used)) for k in ks)
        ids = {self.id(i): at[i] for i in keep}
        for i in keep:
            c, origin, birth, edges = self.cells[i]
            out += c.id + c.h_schema + c.h_payload + c.h_loss + c.h_slot_name + struct.pack("<I", origin) + num(birth, n)
            out += struct.pack("<I", len(c.slots)) + b"".join(c.slots) + (b"\0" * 8 if encoding == "v2" else b"")
            for e in edges:
                out += struct.pack("<I", len(e)) + b"".join(num(at[x], at[i]) for x in e)
            if encoding == "v2":
                refs = [(q, ids[v]) for q, v in enumerate((c.h_payload, *c.slots)) if v in ids and ids[v] < at[i]]
                out += struct.pack("<I", len(refs)) + b"".join(num(q, 1 + len(c.slots)) + num(x, at[i]) for q, x in refs)
        out += struct.pack("<I", len(seals))
        for t, ctx, k, com in seals:
            out += num(at[t], len(keep)) + num(at[ctx], len(keep)) + num(key[k], len(used)) + num(com, n)
        self.bounded = len(bounded)
        return out, keep

    def projection(self, rules: bytes, upto=None, tip="ab" * 20, wpol=None) -> dict:
        inp, keep = self.input(MV.KNOWN_RULES[rules], upto)
        bits = bytes((0x20 if self.p(0.93) else 0) | (0x40 if self.p(0.05) else 0) | int(self.r.random() * 32) for _ in keep)
        self.governing = self.pick([i for i in keep if self.cells[i][0].h_schema == S["scope"]])
        out = struct.pack("<I", keep.index(self.governing)) + bits + bytes(int(self.p(0.8)) for _ in keep)
        wpol = wpol or self.pick(self.pols)
        c = MV.Cell(S["projection"], self.text("main/projection" if self.p(0.95) else "far/projection"), self.text("p"), slots=(self.text(tip), rules, MV.sha256(inp), MV.sha256(out), wpol))
        seals = [seal(k, c.id, self.id(self.governing)) for k in range(4) if self.p(0.7)]
        need = [c.slots[0], wpol, self.atoms[wpol][6:]]
        return {"format": MV.BUNDLE_FORMAT, "cell": c.encode().hex(), "atoms": [self.atoms[h].hex() for h in need],
                "seals": [s.encode().hex() for s in seals], "input": inp.hex(), "output": out.hex()}


def recell(raw: str, how: int, pick) -> str:
    """A cell in hex, spoiled as a cell: another schema, or a slot more or fewer."""
    c = MV.Cell.decode(bytes.fromhex(raw))
    slots = (c.slots + (E,), c.slots[:-1], c.slots)[how]
    return MV.Cell(pick(list(S.values())) if how == 2 else c.h_schema, c.h_slot_name, c.h_payload, c.h_relies, c.h_attests, c.h_supersedes, c.h_retires,
                   c.h_invalidates, c.h_loss, slots).encode().hex()


def swap(w: World, doc: dict) -> None:
    """One member of a bundle replaced by a value of another kind."""
    k = w.pick(sorted(doc))
    doc[k] = w.pick([None, 0, 1, True, "", "zz", "0" * 40, "0" * 39, "00" * 32, "00" * 31, [], {}, [1], {"tip": doc.get("tip")}, *BIG[:3], -1])


def attestation(seed) -> list:
    w = World(("attestation", seed))
    rules = w.pick(RULES)
    w.sparse = w.pick([0.02, 0.06, 0.12])
    w.broken = w.pick([0, 0, 0, 0.3])
    w.fill(6 + int(w.r.random() * 22), rules)
    ds = [i for i in w.of("decision", "contract") if w.cells[i][0].slots[1] == E]
    if not ds:
        return []
    judged = [i for i in ds if any(c[0].h_schema == S["verdict"] and c[0].h_payload == w.id(i) for c in w.cells)]
    d = w.pick(judged or ds)
    pb = w.projection(rules)
    n = len(w.cells)
    for _ in range(w.pick([0, 0, 1, 2])):       # verdicts the tip does not hold
        v = w.verdict(d)
        w.seals += [(v, 0, k, 0) for k in w.some(range(4), 0.6)]
    vs = [i for i, c in enumerate(w.cells) if c[0].h_schema == S["verdict"] and c[0].h_payload == w.id(d) and (i < n or w.p(0.9))]
    if w.p(0.04) and vs:
        vs.remove(w.pick(vs))
    sc = w.governing if w.p(0.97) else 0
    atoms = dict(w.atoms)
    if w.p(0.1):
        del atoms[w.pick([*w.pols, E, *(w.atoms[p][6:] for p in w.pols), *(w.cells[v][0].slots[2] for v in vs), *(w.cells[v][0].h_attests for v in vs)][0:]
                         if E in atoms else [*w.pols, *(w.atoms[p][6:] for p in w.pols), *(w.cells[v][0].slots[2] for v in vs)])]
    b = {"format": MV.ATTESTATION_FORMAT, "cell": w.cells[d][0].encode().hex(), "scope": w.cells[sc][0].encode().hex(),
         "atoms": [a.hex() for a in atoms.values()], "verdicts": [w.cells[v][0].encode().hex() for v in vs],
         "seals": [seal(k, w.id(t), w.id(ctx)).encode().hex() for t, ctx, k, _ in w.seals if t == d or t in vs], "projection": pb}
    if w.p(0.05):
        del b["projection"]
    if w.p(0.25):
        b["atoms"].append(w.pick(ODD_ATOMS).hex())
    if w.p(0.08):
        k = w.pick(["cell", "scope", "projection"])
        if k in b:
            at, k = (b[k], "cell") if k == "projection" else (b, k)
            at[k] = recell(at[k], w.pick(range(3)), w.pick)
    elif w.p(0.05):
        swap(w, w.pick([b, b.get("projection", b)]))
    elif w.p(0.04) and "projection" in b:         # an output of another length, or of a scope there is none, that its cell names
        c = MV.Cell.decode(bytes.fromhex(pb["cell"]))
        n_cells = (len(pb["output"]) // 2 - 4) // 2
        out = bytes.fromhex(pb["output"])
        out = w.pick([out[:4 + n_cells], out[:3 + n_cells], out[:-1], struct.pack("<I", n_cells) + out[4:], struct.pack("<I", n_cells - 1) + out[4:]])
        pb.update(cell=MV.Cell(c.h_schema, c.h_slot_name, c.h_payload, slots=(*c.slots[:3], MV.sha256(out), c.slots[4])).encode().hex(), output=out.hex(), seals=[])
    return [("verify_attestation", (b,), [PKS[k] for k in w.some(range(4), 0.35)])]


def history(seed) -> list:
    w = World(("history", seed))
    rules = w.pick(RULES)
    w.fill(4 + int(w.r.random() * 8), rules)
    wpol = w.pick(w.pols)
    other = World(("history", seed))
    other.pick(RULES)
    other.fill(4 + int(other.r.random() * 8), rules)
    other.r = random.Random(repr(("other", seed)))
    cut = lambda: w.commits if w.p(0.5) else 1 + int(w.r.random() * w.commits)
    a, b = cut(), cut()
    odd = w.pick(["none", "none", "seal moved", "seal gone", "seal by another", "cell gone", "policy", "tip", "output", "threshold", "encoding", "twice", "another"])
    rules_b = rules
    tip_a, tip_b = f"{a:040x}", f"{b:040x}"
    if odd == "seal moved" and other.seals:
        t, ctx, k, com = other.seals.pop(int(w.r.random() * len(other.seals)))
        other.seals.append((t, ctx, k, max(0, com - 1)))
    elif odd == "seal gone" and other.seals:
        other.seals.pop(int(w.r.random() * len(other.seals)))
    elif odd == "seal by another" and other.seals:
        t, ctx, k, com = other.seals.pop()
        other.seals.append((t, ctx, (k + 1) % 4, com))
    elif odd == "twice" and other.seals:
        other.seals.append(other.seals[0])
    elif odd == "cell gone" and len(other.cells) > 2:
        c, origin, birth, edges = other.cells[-1]
        other.cells[-1] = (c, origin, max(0, birth - 1), edges)
    elif odd == "policy" and len(other.pols) > 1:
        h = [x for x in other.pols if x != wpol][-1]
        del other.pols[h]
    elif odd == "threshold":
        h = w.pick(other.pols)
        thr, ks = other.pols[h]
        other.pols[h] = (thr + 1, ks) if w.p(0.5) else (thr, ks[:-1] or ks) if w.p(0.5) else (thr, ks[::-1])
    elif odd == "tip":
        tip_b = "f" * 40
    elif odd == "another":
        other = World(("history", seed, "another"))
        other.fill(5, rules)
        b = other.commits
    elif odd == "encoding":
        rules_b = w.pick(RULES)
    state = w.r.getstate()
    if odd == "cell gone":
        other.cells[-1][3][:] = [[] for _ in range(5)]
    left = w.projection(rules, a, tip_a, wpol)
    if not (odd == "output" or w.p(0.1)):
        w.r.setstate(state)
    other.r = w.r
    right = other.projection(rules_b, b, tip_b, wpol if w.p(0.9) and wpol in other.pols else None)
    return [("compare_projections", (left, right), []), ("compare_projections", (right, left), [])]


def moved(seed) -> list:
    w = World(("input", seed))
    rules = w.pick(RULES)
    w.fill(3 + int(w.r.random() * 5), rules)
    enc = MV.KNOWN_RULES[rules]
    w.input(enc)
    how = (int(w.r.random() * w.bounded), w.p(0.6))
    raw, _ = w.input(enc, None, how)
    if w.p(0.15):
        raw = raw[:int(w.r.random() * len(raw))] if w.p(0.5) else raw + b"\0" * w.pick([1, 4])
    return [("parse_kernel_input", raw, enc)]


# -- the reverse index of a store, and a frame of it -------------------------------------------------------------------
def leaves_of(w: World) -> dict:
    ids = [c[0].id for c in w.cells]
    entry = {i: {k: set() for k in MV.REVINDEX_KINDS} for i in ids}
    for c, _, _, edges in w.cells:
        for k, e in zip(("relies", "attests", "supersedes", "retires", "invalidates"), edges):
            for x in e if k != "relies" else ():
                entry[ids[x]][k].add(c.id)
        if c.h_schema == S["verdict"]:
            for k, x in (("payload", c.h_payload), ("named", c.slots[0])):
                if x in entry:
                    entry[x][k].add(c.id)
    for t, ctx, k, _ in w.seals:
        entry[ids[t]]["seals"].add(seal(k, ids[t], ids[ctx]).id)
    return {i: {k: sorted(v) for k, v in e.items()} for i, e in sorted(entry.items())}


def tree(hashes: list) -> tuple:
    """(root, [path of each leaf]) of the RFC 6962 tree."""
    if len(hashes) == 1:
        return hashes[0], [[]]
    k = 1
    while k * 2 < len(hashes):
        k *= 2
    (a, pa), (b, pb) = tree(hashes[:k]), tree(hashes[k:])
    return MV.sha256(b"\x01" + a + b), [p + [b] for p in pa] + [p + [a] for p in pb]


def indexed(w: World) -> tuple:
    entries = leaves_of(w)
    root, paths = tree([MV._revindex_leaf_hash(i, e) for i, e in entries.items()])
    return root, [{"key": i.hex(), "index": n, "path": [p.hex() for p in paths[n]], **{k: [x.hex() for x in v] for k, v in e.items()}}
                  for n, (i, e) in enumerate(entries.items())]


def frame(seed) -> list:
    w = World(("frame", seed))
    rules = w.pick(RULES)
    w.sparse = 0.02
    w.broken = w.pick([0, 0, 0, 0.3])
    w.fill(5 + int(w.r.random() * 14), rules)
    for _ in range(w.pick([0, 1, 2])):
        scopes = w.of("scope")
        w.scope(before=None if w.p(0.2) else scopes[-1])
    ds = [i for i in w.of("decision", "contract") if w.cells[i][0].slots[1] == E]
    if not ds:
        return []
    judged = [i for i in ds if any(c[0].h_schema == S["verdict"] and c[0].h_payload == w.id(i) for c in w.cells)]
    d = w.pick(judged or ds)
    if w.p(0.6):                                # the common case: a decision with its own policy, endorsed
        d = w.add(S["decision"], w.text("the one"), (w.text("owner"), E, E, w.policy()), relies=w.some(w.of("axiom", "computation"), 0.3))
        for k in range(4):
            v = w.add(S["verdict"], w.id(d), (E, MV.H_ATTESTED, w.text(w.pick(["v1", "v2"]))), attests=[d])
            w.seals.append((v, w.of("scope")[-1], k, 0))
    if w.p(0.25):
        w.add(MV.H_META_SCHEMA, E, (), **{w.pick(["invalidates", "retires", "supersedes"]): [w.pick(range(len(w.cells)))]})
    root, leaves = indexed(w)
    scopes = w.of("scope")
    chain = scopes[:1] if w.p(0.1) else [scopes[-1]]
    while (up := [j for j in scopes if w.cells[chain[-1]][3][2] and j in w.cells[chain[-1]][3][2]]):
        chain.append(up[0])
    tip = hashlib.sha1(repr(seed).encode()).hexdigest()
    pb = w.projection(rules, tip=tip if w.p(0.96) else "0" * 40)
    seals = {seal(k, w.id(t), w.id(ctx)).id: seal(k, w.id(t), w.id(ctx)) for t, ctx, k, _ in w.seals}
    part = {"format": MV.REVINDEX_FORMAT, "tip": tip, "root": root.hex(), "size": len(leaves), "leaves": leaves,
            "cells": [c[0].encode().hex() for c in w.cells], "atoms": [a.hex() for a in w.atoms.values()],
            "seals": [s.encode().hex() for s in seals.values()]}
    root_of = part["root"]
    signers = [MV.sign_revindex_root(SKS[k], root_of, part["size"], tip) for k in range(4) if w.p(0.7)]
    b = {"format": MV.FRAME_ATTESTATION_FORMAT, "tip": tip, "scope": "main", "epoch": w.id(chain[0]).hex(), "rules": rules.hex(),
         "decision": w.id(d).hex(), "grounded": w.p(0.4), "revindex": part, "extra_atoms": [], "scopes": [w.cells[i][0].encode().hex() for i in chain],
         "root_seals": signers, "projection": pb}
    odd = w.pick(["none"] * 8 + ["leaf", "path", "index", "cell", "atom", "seal", "size", "scopes", "roots", "projection", "null", "rules", "swap"])
    if odd in ("leaf", "cell", "atom", "seal"):
        part[{"leaf": "leaves", "cell": "cells", "atom": "atoms", "seal": "seals"}[odd]].pop(int(w.r.random() * len(part[
            {"leaf": "leaves", "cell": "cells", "atom": "atoms", "seal": "seals"}[odd]])) if odd != "seal" or seals else 0) if seals else None
    elif odd == "path":
        lf = w.pick(leaves)
        lf["path"] = lf["path"][:-1] if w.p(0.5) else lf["path"] + ["00" * 32]
    elif odd == "index":
        w.pick(leaves)["index"] = w.pick([0, 1, len(leaves) - 1, len(leaves), -1, True, None, 0.5, *BIG])
    elif odd == "size":
        part["size"] = w.pick([0, 1, len(leaves) - 1, len(leaves) + 1, True, -1, "3", 2.5, *BIG, *(len(leaves) + x for x in WRAPS)])
    elif odd == "scopes":
        b["scopes"] = b["scopes"][:-1] if w.p(0.4) else b["scopes"][::-1] if w.p(0.5) else b["scopes"] + [w.cells[0][0].encode().hex()]
    elif odd == "roots":
        b["root_seals"] = w.pick([None, [], {}, [1], [dict(signers[0], sig="00" * 64)] if signers else [], [dict(signers[0], key="zz")] if signers else []])
    elif odd == "projection":
        del b["projection"]
    elif odd == "null":
        b["projection"] = w.pick([None, 1, []])
    elif odd == "rules":
        b["rules"] = w.pick(RULES).hex()
    elif odd == "swap":
        leaves[0], leaves[-1] = leaves[-1], leaves[0]
    if w.p(0.12):
        swap(w, w.pick([b, b, part, w.pick(leaves), *(signers[:1])]))
    elif w.p(0.06):
        i = w.pick(range(len(b["scopes"]) + 1))
        if i < len(b["scopes"]):
            b["scopes"][i] = recell(b["scopes"][i], w.pick(range(3)), w.pick)
            b["epoch"] = MV.Cell.decode(bytes.fromhex(b["scopes"][0])).id.hex()
        elif "projection" in b and b["projection"] == pb:
            pb["cell"] = recell(pb["cell"], w.pick(range(3)), w.pick)
    return [("verify_frame_attestation", (b,), [PKS[k] for k in w.some(range(4), 0.3)])]


# -- a leaf against one git object -------------------------------------------------------------------------------------
def git(kind: str, raw: bytes) -> bytes:
    return hashlib.sha1(f"{kind} {len(raw)}\0".encode() + raw).digest()


def git_tree(entries: dict) -> bytes:
    return b"".join(b"%s %s\0%s" % (b"40000" if d else b"100644", n.encode(), h) for n, (d, h) in sorted(entries.items()))


def git_store(objects: dict) -> tuple:
    """(commit bytes, {(where, id): the proof's trees and object}) of a store of {(where, id): bytes}."""
    trees: dict = {}
    dirs: dict = {}
    for (where, h), raw in objects.items():
        dirs.setdefault(MV._WHERE[where], {}).setdefault(h[:2], {})[h[2:]] = (False, git("blob", raw))
    wheres = {}
    for wn, subs in dirs.items():
        level = {}
        for hh, files in subs.items():
            trees[wn, hh] = git_tree(files)
            level[hh] = (True, git("tree", trees[wn, hh]))
        trees[wn] = git_tree(level)
        wheres[wn] = (True, git("tree", trees[wn]))
    trees["cas"] = git_tree(wheres)
    top = git_tree({"cas": (True, git("tree", trees["cas"])), "aa": (False, b"\1" * 20), "zz": (False, b"\2" * 20)})
    commit = b"tree " + git("tree", top).hex().encode() + b"\nauthor a <a@a> 1 +0000\n\nm\n"

    def proof(where: str, h: str) -> dict:
        path = [top, trees["cas"]]
        wn = MV._WHERE[where]
        if wn in trees:
            path.append(trees[wn])
            if (wn, h[:2]) in trees:
                path.append(trees[wn, h[:2]])
        out = {"where": where, "id": h, "commit": commit.hex(), "trees": [t.hex() for t in path]}
        if (where, h) in objects:
            out["object"] = objects[where, h].hex()
        return out
    return commit, proof


def fraud(seed) -> list:
    w = World(("fraud", seed))
    w.fill(4 + int(w.r.random() * 8), w.pick(RULES))
    if w.p(0.5):
        w.add(MV.H_META_SCHEMA, E, (), **{k: w.some(range(len(w.cells)), 0.3) for k in ("invalidates", "retires", "supersedes")})
    seals = {seal(k, w.id(t), w.id(ctx)) for t, ctx, k, _ in w.seals}
    objects = {("cell", c[0].id.hex()): c[0].encode() for c in w.cells}
    objects.update({("seal", s.id.hex()): s.encode() for s in seals})
    objects.update({("atom", h.hex()): a for h, a in w.atoms.items()})
    gone = w.pick(sorted(objects)) if w.p(0.15) else None
    if gone:
        del objects[gone]
    commit, proof = git_store(objects)
    entries = leaves_of(w)
    k = w.pick(MV.REVINDEX_KINDS)
    held = [(key, x) for key, e in entries.items() for x in e[k]]
    pool = sorted(s.id for s in seals) if k == "seals" else sorted(c[0].id for c in w.cells)
    key, oid = w.pick(held) if held and w.p(0.7) else (w.pick(entries), w.pick(pool) if pool else w.id(0))
    lie = w.p(0.8)
    omits = oid in entries[key][k]
    if lie:
        entries[key][k] = [x for x in entries[key][k] if x != oid] if omits else sorted(entries[key][k] + [oid])
    root, paths = tree([MV._revindex_leaf_hash(i, e) for i, e in entries.items()])
    n = list(entries).index(key)
    lf = {"key": key.hex(), "index": n, "path": [p.hex() for p in paths[n]], **{kk: [x.hex() for x in v] for kk, v in entries[key].items()}}
    proofs = [proof("seal" if k == "seals" else "cell", oid.hex())]
    c = next((c[0] for c in w.cells if c[0].id == oid), None)
    if c is not None and k in ("attests", "invalidates", "retires", "supersedes") and getattr(c, "h_" + k) != E and w.p(0.9):
        proofs.append(proof("atom", getattr(c, "h_" + k).hex()))
    b = {"format": MV.FRAUD_PROOF_FORMAT, "tip": git("commit", commit).hex(), "root": root.hex(), "size": len(entries),
         "fraud": {"leaf": lf, "kind": k, "id": oid.hex(), "omits": omits if w.p(0.93) else not omits, "proofs": proofs}}
    odd = w.pick(["none"] * 9 + ["object", "no object", "tree", "trees", "commit", "tip", "where", "empty", "id", "kind", "size", "size", "index", "extra", "cut"])
    pr = w.pick(proofs)
    if odd == "object":
        pr["object"] = "00"
    elif odd == "no object":
        pr.pop("object", None)
    elif odd == "tree":
        i = int(w.r.random() * len(pr["trees"]))
        pr["trees"][i] = pr["trees"][i] + "00"
    elif odd == "trees":
        pr["trees"] = pr["trees"][:-1] if w.p(0.5) else pr["trees"] + pr["trees"][-1:]
    elif odd == "commit":
        raw = w.pick([commit[:45], b"tree " + commit[5:45] + b" x", b"tres" + commit[4:], commit + b"x"])
        pr["commit"] = raw.hex()
        if w.p(0.7):
            b["tip"] = git("commit", raw).hex()
            for x in proofs:
                x["commit"] = raw.hex()
    elif odd == "tip":
        b["tip"] = w.pick(["0" * 40, "0" * 39, "z" * 40, None])
    elif odd == "where":
        pr["where"] = w.pick(["cell", "seal", "atom", "cells"])
    elif odd == "empty":
        b["fraud"]["proofs"] = proofs[1:]
    elif odd == "id":
        pr["id"] = w.pick([pr["id"][:-1], pr["id"].upper(), 5])
    elif odd == "kind":
        b["fraud"]["kind"] = w.pick(["relies", *MV.REVINDEX_KINDS])
    elif odd == "size":
        b["size"] = w.pick([0, True, -1, len(entries) + 1, 1.0, *BIG, *(len(entries) + x for x in WRAPS * 3)])
    elif odd == "index":
        lf["index"] = w.pick([len(entries), -1, True, 0, *BIG])
    elif odd == "extra":
        pr["object"] = "55544638"
    elif odd == "cut":
        lf["path"] = lf["path"][1:]
    elif w.p(0.12):
        swap(w, w.pick([b, b["fraud"], lf, pr]))
    return [("judge_portable", (b,), [])]


def places(x, at=()):
    """The path of every member at any depth of a JSON value."""
    for k in x if isinstance(x, dict) else range(len(x)) if isinstance(x, list) else ():
        yield (*at, k)
        yield from places(x[k], (*at, k))


def get(doc, path):
    return functools.reduce(lambda x, step: x[step], path, doc)


ODD_MEMBERS = [None, 0, 1, -1, True, False, "", "zz", "0" * 40, "0" * 39, "00" * 32, "00" * 31, "A" * 64, "ff" * 32, " " + "00" * 32, "00" * 32 + "\n", "\u0663",
               "\ud83d", [], {}, [1], [[]], [None], {"": 0}, 1.5, 1e300, 2**53, 2**64 + 1]


def damaged(seed) -> list:
    """The worlds above spoil what each names; here nobody chose the place."""
    r = random.Random(f"damaged {seed}")
    made = {k: f for k, f in KINDS.items() if k not in ("input", "damaged")}
    out = []
    for fn, bundles, arg in made[r.choice(sorted(made))](r.randrange(2000)):
        bundles = copy.deepcopy(list(bundles))
        doc = r.choice(bundles)
        for _ in range(r.choice((1, 1, 1, 2))):
            *above, k = r.choice(list(places(doc)))
            at = get(doc, above)
            how, v = r.choice(("drop", "odd", "odd", "odd", "twice", "cut", "case", "turn", "cell", "other")), at[k]
            if how in ("cell", "other"):         # a cell of another arity or schema; a member that stands elsewhere in the bundle
                held = [p for p in places(doc) if how == "other" or str(get(doc, p)).startswith("56415231")]
                *above, last = p = r.choice(held or [(*above, k)])
                if how == "other":
                    at[k] = copy.deepcopy(get(doc, p))
                elif held:
                    get(doc, above)[last] = recell(get(doc, p), r.choice(range(3)), r.choice)
            elif how == "drop":
                del at[k]
            elif how == "twice" and isinstance(at, list):
                at.append(copy.deepcopy(v))
            elif how == "cut" and isinstance(v, (str, list)):
                at[k] = v[:-1]
            elif how == "case" and isinstance(v, str):
                at[k] = v.upper()
            elif how == "turn" and isinstance(v, list):
                at[k] = v[::-1]
            else:
                at[k] = r.choice(ODD_MEMBERS)
        out.append((fn, tuple(bundles), arg))
    return out


KINDS = {"attestation": attestation, "history": history, "input": moved, "frame": frame, "fraud": fraud, "damaged": damaged}


def repaired() -> list:
    """What random worlds showed on 2026-12-23 and since, a case of its own for each: [(name, function, bundles)]. Before the repair the two files
    answered it differently, or the Python file crashed on it. (A fifth difference, of rosters that contradict each
    other, is the world `history 399` of SEEDS.)"""
    def lies(b) -> bool:
        try:
            return type(b.get("size")) is int and MV.judge_portable(b)["refuted"]
        except (ValueError, KeyError, TypeError):
            return False
    seed = next(s for s in range(1000) if lies(fraud(s)[0][1][0]))
    out = []

    def spoiled(name, change) -> None:
        b = fraud(seed)[0][1][0]
        change(b)
        out.append((name, "judge_portable", (b,)))
    for more in (32, 33):
        spoiled(f"a size larger by 2^{more}", lambda b: b.update(size=b["size"] + 2**more))
    spoiled("omits is an empty list", lambda b: b["fraud"].update(omits=[]))
    for name, leaf in (("text", "x"), ("a list", []), ("null", None)):
        spoiled(f"a leaf that is {name}", lambda b: b["fraud"].update(leaf=leaf))
    for name, proofs in (("text", "x"), ("a list of numbers", [1]), ("an object", {})):
        spoiled(f"proofs that are {name}", lambda b: b["fraud"].update(proofs=proofs))

    spoiled("a leaf without its index", lambda b: b["fraud"]["leaf"].pop("index"))     # 2026-12-27: JavaScript judged it, Python refused it

    # a frame that lacks every cell its decision's judges are: the refusal names the smallest id. The payload names a
    # smaller one than attests does, so an order of finding is not the order of ids
    for s in range(4000):
        for _, (b,), _ in frame(s)[:1]:
            leaves = b.get("revindex", {}).get("leaves", []) if isinstance(b.get("revindex"), dict) else []
            leaf = next((x for x in leaves if isinstance(x, dict) and x.get("key") == b.get("decision")), {})
            attests, payload = leaf.get("attests") or [], leaf.get("payload") or []
            if not attests or not payload or min(payload) >= min(attests):
                continue
            try:
                MV.verify_frame_attestation(b)
            except (ValueError, KeyError, TypeError, AttributeError):
                continue
            gone = {*attests, *payload}
            b["revindex"]["cells"] = [c for c in b["revindex"]["cells"] if hashlib.sha256(bytes.fromhex(c)).hexdigest() not in gone]
            out.append(("a frame without its judges", "verify_frame_attestation", (b,)))
            return out + misshapen() + refusals()
    raise AssertionError("no world whose payload names the smallest judge")


def misshapen() -> list:
    """Cells whose slots are not their schema's, and a frame about a verdict: before 2026-12-29 the Python file crashed on
    them, and the JavaScript file read on with no value where a slot was missing."""
    def reads(fn, b) -> bool:
        try:
            return "accepted" in fn(b)
        except (ValueError, KeyError, TypeError):
            return False
    b = next(b for s in range(1000) for _, (b,), _ in attestation(s) if reads(MV.verify_attestation, b) and b["verdicts"])
    out = []
    for name, how in (("no slot", lambda c: ()), ("a slot less", lambda c: c.slots[:-1]), ("a slot more", lambda c: (*c.slots, E))):
        for member in ("verdicts", "scope"):
            c = MV.Cell.decode(bytes.fromhex(b[member] if member == "scope" else b[member][0]))
            raw = replace(c, slots=how(c)).encode().hex()
            changed = dict(b, scope=raw) if member == "scope" else dict(b, verdicts=[raw, *b["verdicts"]])
            out.append((f"{member} with {name}", "verify_attestation", (changed,)))
    b = next(b for s in range(1000) for _, (b,), _ in frame(s) if reads(MV.verify_frame_attestation, b) and next(
        x for x in b["revindex"]["leaves"] if x["key"] == b["decision"])["payload"])
    judge = next(x for x in b["revindex"]["leaves"] if x["key"] == b["decision"])["payload"][0]
    return [*out, ("a frame about a verdict", "verify_frame_attestation", (dict(b, decision=judge),))]


def refusals() -> list:
    """For each refusal of these that no other vector holds, the smallest bundle of some worlds that earns it, made from one that reads."""
    def without(b, field, i):
        part = b["revindex"]
        return dict(b, revindex=dict(part, **{field: part[field][:i] + part[field][i + 1:]}))

    def recut(raw, **change):
        return replace(MV.Cell.decode(bytes.fromhex(raw)), **change).encode().hex()

    def each_less(field):
        return lambda b: [without(b, field, i) for i in range(len(b["revindex"][field]))]

    def about(b):
        return [dict(b, decision=x["key"]) for x in b["revindex"]["leaves"]]

    def slot1(raw):
        c = MV.Cell.decode(bytes.fromhex(raw))
        return (c.slots[0], c.id, *c.slots[2:])

    def rootseal(b, **change):
        return [dict(b, root_seals=[dict(x, **change), *b["root_seals"][1:]]) for x in b["root_seals"][:1]]
    of = {"verify_attestation": attestation, "verify_frame_attestation": frame}
    rows = [
        ("verify_attestation", "bundle cell is not a contract or decision", lambda b: [dict(b, cell=b["scope"])]),
        ("verify_attestation", "a decision that requires a computation needs replay", lambda b: [dict(b, cell=recut(b["cell"], slots=slot1(b["cell"])))]),
        ("verify_attestation", "bundle scope is not a scope cell", lambda b: [dict(b, scope=b["cell"])]),
        ("verify_attestation", "a seal in the bundle names an unrelated cell", lambda b: [dict(b, seals=b["seals"] + b["projection"]["seals"])]),
        ("verify_attestation", "bundle cell is not a projection", lambda b: [dict(b, projection=dict(b["projection"], cell=b["scope"]))]),
        ("verify_attestation", "the projection in an attestation bundle must carry its input and output",
         lambda b: [dict(b, projection={k: v for k, v in b["projection"].items() if k not in ("input", "output")})]),
        ("verify_frame_attestation", "no leaf for ", each_less("leaves")),
        ("verify_frame_attestation", "no atom ", each_less("atoms")),
        ("verify_frame_attestation", "a seal on a watched cell is not in the revindex frame", each_less("seals")),
        ("verify_frame_attestation", "frame lacks scope admission policy atoms", each_less("atoms")),
        ("verify_frame_attestation", "frame lacks the evaluator policy atoms", each_less("atoms")),
        ("verify_frame_attestation", "frame decision cell is not a contract or decision", about),
        ("verify_frame_attestation", "a decision that requires a computation needs replay", about),
        ("verify_frame_attestation", "frame scope cell is malformed", lambda b: [
            dict(b, scopes=[c, *b["scopes"][1:]], epoch=MV.sha256(bytes.fromhex(c)).hex()) for c in b["revindex"]["cells"]]),
        ("verify_frame_attestation", "frame scope chain is broken", lambda b: [dict(b, scopes=b["scopes"] + b["scopes"][:1])]),
        ("verify_frame_attestation", "frame root_seals must be a list", lambda b: [dict(b, root_seals={})]),
        ("verify_frame_attestation", "frame root seal must be an object", lambda b: [dict(b, root_seals=[1])]),
        ("verify_frame_attestation", "revindex root seal signature invalid", lambda b: rootseal(b, sig="00" * 64)),
        ("verify_frame_attestation", "non-hexadecimal number found in fromhex()", lambda b: [dict(b, tip="zz" * 20, revindex=dict(b["revindex"], tip="zz" * 20))]),
    ]
    good: dict = {fn: [] for fn in of}
    for fn, make in of.items():
        for s in range(50):
            for _, (b,), _ in make(s):
                if isinstance(told(fn, b), dict) and isinstance(b.get("projection"), dict):
                    good[fn].append(b)
        good[fn].sort(key=lambda b: len(json.dumps(b)))
    out = []
    for fn, words, change in rows:
        try:
            out.append((f"refused: {words.strip()}", fn, (next(x for b in good[fn] for x in change(b) if str(told(fn, x)).startswith(words)),)))
        except StopIteration:
            raise AssertionError(f"no world is refused so: {fn}: {words}") from None
    return out


def told(fn, b):
    """What the Python file answers: the result, or the words of its refusal."""
    try:
        return getattr(MV, fn)(b)
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        return str(e)


def record(rec, kind: str, seed: int) -> None:
    """Give one world to a tools/verify_vectors.py Recorder."""
    for fn, what, arg in KINDS[kind](seed):
        source = f"worlds: {kind} {seed}"
        rec.parse(what, arg, source) if fn == "parse_kernel_input" else rec.call(fn, what, arg, (), source)


def recorder():
    sys.path[:0] = [str(ROOT / "tools")]
    import verify_vectors as VV
    return VV.Recorder()


def compare(first: int, count: int) -> dict:
    rec = recorder()
    for kind in KINDS:
        for seed in range(first, first + count):
            record(rec, kind, seed)
    return ask(rec)


def ask(rec) -> dict:
    """What verify/check_vectors.mjs says of the recorded inputs, answered first by verify/minds_verify.py."""
    import verify_vectors as VV
    for v in rec.vectors:
        v["answer"] = VV.answer(v, rec.blobs)
    doc = {"format": VV.FORMAT, "blobs": {h: VV._blob_text(b) for h, b in rec.blobs.items()}, "vectors": rec.vectors}
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "worlds.json"
        f.write_text(json.dumps(doc))
        r = subprocess.run(["node", str(ROOT / "verify" / "check_vectors.mjs"), str(f)], capture_output=True, text=True)
    if not r.stdout:
        raise SystemExit(r.stderr[-2000:])
    got = json.loads(r.stdout)
    turned = {"extends": "behind", "behind": "extends"}      # which of two histories is named first changes nothing else
    told = [(v["source"], json.loads(v["answer"]["result"])) for v in rec.vectors if v["source"].startswith("worlds: history ") and "result" in v["answer"]]     # of `damaged`, each order is spoiled by itself
    odd = [x[0] for x, y in zip(told[::2], told[1::2]) if (x[1]["relation"], x[1]["first_difference"], x[1]["equivocation"])
           != (turned.get(y[1]["relation"], y[1]["relation"]), y[1]["first_difference"], y[1]["equivocation"])]
    return dict(got, turned=len(odd), odd=odd[:5])


if __name__ == "__main__":
    if len(sys.argv) != 4 or sys.argv[1] != "compare":
        sys.exit(__doc__)
    got = compare(int(sys.argv[2]), int(sys.argv[3]))
    print(json.dumps(got))
    sys.exit(1 if got["differences"] or got["turned"] else 0)
