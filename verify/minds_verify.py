#!/usr/bin/env python3
"""VARS-1 offline bundle verifier (VARS-1-SPEC.md §4.4): one file, standard library only.

Checks a projection bundle or an attestation bundle with no repository, no git, no network and no sibling checkout:
copy this file anywhere and run

    python3 -I minds_verify.py verify-attestation BUNDLE.json --require PUBKEY [--require PUBKEY]...
    python3 -I minds_verify.py verify-projection BUNDLE.json --require PUBKEY [--require PUBKEY]...
    python3 -I minds_verify.py inspect-attestation|inspect-projection BUNDLE.json

`verify-*` trusts only keys the reader names; `inspect-*` checks a bundle against its own policies and claims no
trust. With `--kernel RULES.wasm`, a reader who has Node also runs the projection's rules module on its input, so the
output is checked here rather than taken on its witnesses' word.

`vars1.py` delegates its bundle checks here, so there is one implementation. Every result carries `explain`: which
witnesses and keys were counted, which verifiers were blocked, the scope epoch, the policy, why a pinned key is
missing, and whether the rules identity is one this verifier interprets. `explain` is derived from the bundle by the
same computation as the verdict fields; it is a reading aid, not authority, and a reader who doubts it recomputes.
"""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import struct
import subprocess
import sys
from dataclasses import dataclass
from functools import lru_cache
from collections import Counter
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Optional, Set, Tuple

# ---------------------------------------------------------------------------
# Pure-Python RFC 8032 Ed25519 + Warrant `weak_public_key` filter
# ---------------------------------------------------------------------------
_Q = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, _Q - 2, _Q) % _Q
_I = pow(2, (_Q - 1) // 4, _Q)

# Exact 10 small-order / torsion encodings from `warrant/warrant/keys.py:18-29`
_WEAK_PUBKEYS: Set[bytes] = {
    bytes.fromhex(h)
    for h in (
        "0100000000000000000000000000000000000000000000000000000000000000",
        "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
        "0000000000000000000000000000000000000000000000000000000000000080",
        "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
        "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
        "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
        "0000000000000000000000000000000000000000000000000000000000000000",
        "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
        "0100000000000000000000000000000000000000000000000000000000000080",
        "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    )
}


def weak_public_key(raw: bytes) -> bool:
    """True iff `raw` is not a 32-byte strong canonical Ed25519 public key (`warrant/keys.py:32-35`)."""
    if not isinstance(raw, bytes) or len(raw) != 32 or raw in _WEAK_PUBKEYS:
        return True
    return (int.from_bytes(raw, "little") & ((1 << 255) - 1)) >= _Q


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_D * y * y + 1, _Q - 2, _Q) % _Q
    x = pow(xx, (_Q + 3) // 8, _Q)
    if (x * x - xx) % _Q != 0:
        x = (x * _I) % _Q
    return _Q - x if x % 2 != 0 else x


_BY = 4 * pow(5, _Q - 2, _Q) % _Q
_BX = _xrecover(_BY)
_B = (_BX % _Q, _BY % _Q, 1, (_BX * _BY) % _Q)


def _ed_add(P: Tuple[int, int, int, int], Qp: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = P
    x2, y2, z2, t2 = Qp
    a = (y1 - x1) * (y2 - x2) % _Q
    b = (y1 + x1) * (y2 + x2) % _Q
    c = t1 * 2 * _D * t2 % _Q
    dd = z1 * 2 * z2 % _Q
    e, f, g, h = b - a, dd - c, dd + c, b + a
    return (e * f % _Q, g * h % _Q, f * g % _Q, e * h % _Q)


def _ed_mul(P: Tuple[int, int, int, int], e: int) -> Tuple[int, int, int, int]:
    R = (0, 1, 1, 0)
    addend = P
    while e > 0:
        if e & 1:
            R = _ed_add(R, addend)
        addend = _ed_add(addend, addend)
        e >>= 1
    return R


def _ed_enc(P: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = P
    zi = pow(z, _Q - 2, _Q)
    x, y = (x * zi) % _Q, (y * zi) % _Q
    out = bytearray(y.to_bytes(32, "little"))
    out[31] |= (x & 1) << 7
    return bytes(out)


@lru_cache(maxsize=4096)
def _ed_dec(s: bytes) -> Tuple[int, int, int, int]:
    if len(s) != 32:
        raise ValueError("invalid Ed25519 point length")
    y = int.from_bytes(s, "little") & ((1 << 255) - 1)
    if y >= _Q:
        raise ValueError("Ed25519 y out of range")
    sign = (s[31] >> 7) & 1
    x = _xrecover(y)
    if (x * x * (_D * y * y + 1) - (y * y - 1)) % _Q != 0 or (x == 0 and sign == 1):
        raise ValueError("point not on Curve25519")
    if (x & 1) != sign:
        x = _Q - x
    return (x, y, 1, (x * y) % _Q)


@lru_cache(maxsize=4096)
def ed25519_pubkey(sk: bytes) -> bytes:
    if len(sk) != 32:
        raise ValueError("Ed25519 secret key must be 32 bytes")
    h = hashlib.sha512(sk).digest()
    a = (int.from_bytes(h[:32], "little") & ((1 << 254) - 8)) | (1 << 254)
    return _ed_enc(_ed_mul(_B, a))


@lru_cache(maxsize=4096)
def ed25519_sign(sk: bytes, msg: bytes) -> bytes:
    h = hashlib.sha512(sk).digest()
    a = (int.from_bytes(h[:32], "little") & ((1 << 254) - 8)) | (1 << 254)
    pk = _ed_enc(_ed_mul(_B, a))
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % _L
    R = _ed_enc(_ed_mul(_B, r))
    k = int.from_bytes(hashlib.sha512(R + pk + msg).digest(), "little") % _L
    S = (r + k * a) % _L
    return R + S.to_bytes(32, "little")


@lru_cache(maxsize=4096)
def ed25519_verify(pk: bytes, msg: bytes, sig: bytes) -> bool:
    if weak_public_key(pk) or not isinstance(sig, bytes) or len(sig) != 64:
        return False
    if weak_public_key(sig[:32]):
        return False
    try:
        A, R = _ed_dec(pk), _ed_dec(sig[:32])
    except ValueError:
        return False
    S = int.from_bytes(sig[32:], "little")
    if S >= _L:
        return False
    k = int.from_bytes(hashlib.sha512(sig[:32] + pk + msg).digest(), "little") % _L
    return _ed_enc(_ed_mul(_B, S)) == _ed_enc(_ed_add(R, _ed_mul(A, k)))

# ---------------------------------------------------------------------------
# §1 Intrinsic Constants & Hash Helpers
# ---------------------------------------------------------------------------
def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


MAX_INT = 2**53 - 1
MAX_STATE_BYTES = 64 * 1024 * 1024
MAX_UTF8_BYTES = 64 * 1024
MAX_LOSS_BYTES = 4096
MAX_HVEC_LEN = 65535

H_I = bytes.fromhex("2f33694d09810641fa5b8c47a7c0dc42e1b99eb8c9784a00aaee9a66330f4162")
H_K = bytes.fromhex("bc0c2fe26e44e2aed8ce500a74963bc270fd4a49ec0c2e4837ce7a64bb0a486c")
H_S = bytes.fromhex("887045bc22935aec5cba2dc11400d4e4357bc34d06681a6e92f06e7795b1f8a6")
H_FALSE = bytes.fromhex("65cd957fee7ec9fb310bc9d9712cec1726c78f8026fda679ac8f237938a32098")
H_INVALID = bytes.fromhex("af69b5176c7ac3855c2eac3d1f6159c74d5328e92aac0a33cdba68bbaeba4507")

H_EMPTY = sha256(b"HVEC")
H_META_SCHEMA = sha256(b"VARS-META-SCHEMA-V1")
H_ZERO = sha256(b"U64\x00" + b"\x00" * 8)

H_NORMAL_FORM = sha256(b"UTF8NORMAL_FORM")
H_PAUSED = sha256(b"UTF8PAUSED")
H_BLOCKED_REF = sha256(b"UTF8BLOCKED_REFERENCE")
H_CYCLE_PROVEN = sha256(b"UTF8CYCLE_PROVEN")
H_REPLAYED = sha256(b"UTF8REPLAYED")
H_ATTESTED = sha256(b"UTF8ATTESTED")
H_VERDICT_INVALID = sha256(b"UTF8INVALID")
H_NOT_ASSESSED = sha256(b"UTF8NOT_ASSESSED")
H_PROVISIONAL = sha256(b"UTF8provisional")
H_OWNER = sha256(b"UTF8owner")

# The rules identities this verifier interprets, each with the kernel input encoding it reads (§4.3, RULES-V2.md §3):
# `kernel/lens.wasm` (v1); `kernel/` built with `commit-bound` (v1b: v1's encoding and output, one more refusal); and
# `kernel2/lens2.wasm` (v2: typed references, listed in the input). They are only names here; nothing is executed. A
# projection that names other rules is reported as unsupported, never read. `vars1.py` refuses to load unless every
# rules identity it implements is one of these, with its encoding; a release profile (`tools/minds_chain.py`) reads
# this table from the file's bytes, so it stays one row per line: id, encoding, name.
KNOWN_RULES_TABLE = """
874e714dd14e6d7c144a4c377ae649f4124ea3788b17fa1ff86cf1be8a168ecb v1 H_LENS_KERNEL
2a2e440a548b73adbb3072c23e21ee8d9d7bd7867fa7bc3e38150c477f1b11cd v1 H_LENS_KERNEL_V1B
1ca798b5013bf45735d3de836ecff23ca148e5bac2f6ca2c7d6289c2cf26707e v2 H_LENS_KERNEL_V2
"""
_RULES_ROWS = [row.split(" ") for row in KNOWN_RULES_TABLE.strip("\n").split("\n")]
KNOWN_RULES: Dict[bytes, str] = {bytes.fromhex(h): enc for h, enc, _ in _RULES_ROWS}
_RULES_BY_NAME = {name: bytes.fromhex(h) for h, _, name in _RULES_ROWS}
H_LENS_KERNEL = _RULES_BY_NAME["H_LENS_KERNEL"]
H_LENS_KERNEL_V1B = _RULES_BY_NAME["H_LENS_KERNEL_V1B"]
H_LENS_KERNEL_V2 = _RULES_BY_NAME["H_LENS_KERNEL_V2"]
KERNEL2_MAGIC = 0x32524156  # "VAR2": the first word of a v2 kernel input


MAX_KIN1_BYTES = 1 << 20  # a rules input carried as an atom (KIN1, §1.1): the counterexample of a rules change


class VarsError(ValueError):
    """Raised when an Atom, Cell, Seal, or Admission Gate check fails."""

# ---------------------------------------------------------------------------
# §1.1 Class 0: Atom Encoding & Validation
# ---------------------------------------------------------------------------
def atom_u64(val: int) -> bytes:
    if type(val) is not int or not (0 <= val <= MAX_INT):
        raise VarsError(f"U64 out of domain 0..2^53-1: {val!r}")
    return b"U64\x00" + val.to_bytes(8, "big")


def parse_u64(raw: bytes) -> int:
    if len(raw) != 12 or raw[:4] != b"U64\x00":
        raise VarsError("invalid U64 atom")
    val = int.from_bytes(raw[4:], "big")
    if val > MAX_INT:
        raise VarsError(f"U64 exceeds 2^53-1: {val}")
    return val


def atom_utf8(text: str) -> bytes:
    if not isinstance(text, str):
        raise VarsError("UTF8 atom requires str")
    raw = text.encode("utf-8")
    validate_utf8_atom(b"UTF8" + raw)
    return b"UTF8" + raw


def parse_utf8(raw: bytes) -> str:
    validate_utf8_atom(raw)
    return raw[4:].decode("utf-8")


def validate_utf8_atom(raw: bytes) -> None:
    if len(raw) < 4 or raw[:4] != b"UTF8":
        raise VarsError("missing UTF8 magic")
    body = raw[4:]
    if len(body) > MAX_UTF8_BYTES:
        raise VarsError("UTF8 atom exceeds 64 KiB")
    if b"\x00" in body or b"\r" in body:
        raise VarsError("UTF8 atom contains NUL or CR byte")
    if body and (body[0] in (0x20, 0x09, 0x0A) or body[-1] in (0x20, 0x09, 0x0A)):
        raise VarsError("UTF8 atom has leading or trailing ASCII whitespace")
    try:
        body.decode("utf-8", errors="strict")
    except UnicodeDecodeError as e:
        raise VarsError(f"invalid UTF-8: {e}") from None


def atom_hvec(hashes: Iterable[bytes], *, sorted_set: bool = True) -> bytes:
    items = list(hashes)
    for h in items:
        if not isinstance(h, bytes) or len(h) != 32:
            raise VarsError("HVEC element must be 32 bytes")
    if sorted_set:
        items = sorted(set(items))
    if len(items) > MAX_HVEC_LEN:
        raise VarsError("HVEC exceeds 65535 elements")
    return b"HVEC" + b"".join(items)


def parse_hvec(raw: bytes, *, require_sorted: bool = True) -> List[bytes]:
    if len(raw) < 4 or raw[:4] != b"HVEC" or (len(raw) - 4) % 32 != 0:
        raise VarsError("invalid HVEC atom layout")
    n = (len(raw) - 4) // 32
    if n > MAX_HVEC_LEN:
        raise VarsError("HVEC exceeds 65535 elements")
    items = [raw[4 + 32 * i : 4 + 32 * (i + 1)] for i in range(n)]
    if require_sorted:
        for i in range(len(items) - 1):
            if items[i] >= items[i + 1]:
                raise VarsError("HVEC elements are not strictly ascending")
    return items


def atom_pol1(threshold: int, pubkeys_hvec_hash: bytes) -> bytes:
    if type(threshold) is not int or not (1 <= threshold <= MAX_HVEC_LEN):
        raise VarsError(f"invalid POL1 threshold: {threshold}")
    if len(pubkeys_hvec_hash) != 32:
        raise VarsError("POL1 pubkeys_hvec_hash must be 32 bytes")
    return b"POL1" + threshold.to_bytes(2, "big") + pubkeys_hvec_hash


def parse_pol1(raw: bytes) -> Tuple[int, bytes]:
    if len(raw) != 38 or raw[:4] != b"POL1":
        raise VarsError("invalid POL1 atom")
    threshold = int.from_bytes(raw[4:6], "big")
    if threshold < 1:
        raise VarsError("POL1 threshold must be >= 1")
    return threshold, raw[6:38]

MAX_DIGITS = 64  # of a whole number in JSON: Python reads 4300 and refuses more, or any number, by its version and its settings


def _whole(digits: str) -> int:
    if len(digits.lstrip("-")) > MAX_DIGITS:
        raise VarsError(f"a whole number of more than {MAX_DIGITS} digits")
    return int(digits)


def validate_atom(raw: bytes, extended: Optional[Callable[[bytes], None]] = None) -> None:
    """Refuse an atom that is not well formed. SGS1 states and SigmaNodeV2 nodes need Book I (sigma-glyph) to decode:
    `extended` checks them, and without it (offline) they are refused, since no bundle check reads one."""
    if not raw:
        raise VarsError("empty atom")
    if raw[:4] == b"UTF8":
        validate_utf8_atom(raw)
    elif raw[:4] == b"U64\x00":
        parse_u64(raw)
    elif raw[:4] == b"HVEC":
        parse_hvec(raw, require_sorted=False)
    elif raw[:4] == b"POL1":
        parse_pol1(raw)
    elif raw[:4] == b"SGS1" or (raw[:8] != b"\x00asm\x01\x00\x00\x00" and raw[0] in (0x00, 0x01, 0x02, 0xFF)):
        if extended is None:
            raise VarsError("an SGS1 state or SigmaNodeV2 node needs Book I to check: not checkable offline")
        extended(raw)
    elif raw[:1] == b"{":
        try:
            doc = json.loads(raw.decode("utf-8"), parse_int=_whole)
            again = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("utf-8")
        except Exception as e:  # nested deeper than this interpreter reads, or reads but does not write, is refused too
            raise VarsError(f"invalid JSON atom: {e}") from None
        if again != raw:
            raise VarsError("non-canonical JSON atom")
        hex64 = lambda v: isinstance(v, str) and len(v) == 64 and all(ch in "0123456789abcdef" for ch in v)
        if doc.get("schema") == "sigma-resume.root@draft-1":
            if set(doc) != {"schema", "runtime_semantics_id", "cost_model_id", "input_term_hash", "environment_id"} \
                    or not all(isinstance(doc[k], str) and doc[k] for k in ("runtime_semantics_id", "cost_model_id")) \
                    or not hex64(doc["input_term_hash"]) or not hex64(doc["environment_id"]):
                raise VarsError("ComputationRoot must have exactly its five fields, well typed")
        elif doc.get("schema") == "sigma-resume.environment@draft-1":
            hs = doc.get("hashes")
            if set(doc) != {"schema", "hashes"} or not isinstance(hs, list) or not all(hex64(x) for x in hs) \
                    or hs != sorted(set(hs)) or len(hs) > MAX_HVEC_LEN:
                raise VarsError("Environment must be its schema and a sorted, distinct list of hashes")
        else:
            raise VarsError("unknown JSON atom schema")
    elif raw[:4] == b"KIN1":
        if len(raw) - 4 > MAX_KIN1_BYTES:
            raise VarsError("KIN1 rules input over 1 MiB")  # any bytes: an input of rules, valid or not (§4.3)
    elif raw[:8] == b"\x00asm\x01\x00\x00\x00":
        pass  # a wasm module: identity is its hash; only the rules this host implements are ever executed
    else:
        raise VarsError(f"unrecognized atom prefix: {raw[:4]!r}")

# ---------------------------------------------------------------------------
# §1.2 Class 1: Unsigned VAR1 Cell (`296 + 32*K` bytes)
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Cell:
    h_schema: bytes
    h_slot_name: bytes
    h_payload: bytes
    h_relies: bytes = H_EMPTY
    h_attests: bytes = H_EMPTY
    h_supersedes: bytes = H_EMPTY
    h_retires: bytes = H_EMPTY
    h_invalidates: bytes = H_EMPTY
    h_loss: bytes = H_EMPTY
    slots: Tuple[bytes, ...] = ()

    def encode(self) -> bytes:
        k = len(self.slots)
        if k > 64:
            raise VarsError(f"arity {k} > 64")
        fields = [
            self.h_schema, self.h_slot_name, self.h_payload,
            self.h_relies, self.h_attests, self.h_supersedes,
            self.h_retires, self.h_invalidates, self.h_loss,
            *self.slots,
        ]
        for f in fields:
            if not isinstance(f, bytes) or len(f) != 32:
                raise VarsError("all Cell slots must be 32-byte hashes")
        if (self.h_supersedes != H_EMPTY or self.h_retires != H_EMPTY) and self.h_loss == H_EMPTY:
            raise VarsError("H_loss is mandatory when H_supersedes or H_retires is non-empty")
        header = b"VAR1\x00\x00\x00" + bytes([k])
        return header + b"".join(fields)

    @property
    def id(self) -> bytes:
        return sha256(self.encode())

    @staticmethod
    def decode(raw: bytes) -> "Cell":
        if len(raw) < 296 or raw[:4] != b"VAR1":
            raise VarsError("missing VAR1 magic or short cell")
        if raw[4:7] != b"\x00\x00\x00":
            raise VarsError("VAR1 reserved header bytes must be 0x000000")
        k = raw[7]
        if k > 64 or len(raw) != 296 + 32 * k:
            raise VarsError("invalid VAR1 arity or byte length")
        words = [raw[8 + 32 * i : 8 + 32 * (i + 1)] for i in range(9 + k)]
        cell = Cell(
            h_schema=words[0],
            h_slot_name=words[1],
            h_payload=words[2],
            h_relies=words[3],
            h_attests=words[4],
            h_supersedes=words[5],
            h_retires=words[6],
            h_invalidates=words[7],
            h_loss=words[8],
            slots=tuple(words[9:]),
        )
        if (cell.h_supersedes != H_EMPTY or cell.h_retires != H_EMPTY) and cell.h_loss == H_EMPTY:
            raise VarsError("eviction cell missing H_loss")
        return cell


# ---------------------------------------------------------------------------
# §1.3 Class 2: Detached SEAL (`164` bytes)
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Seal:
    h_target: bytes
    h_scope_ctx: bytes
    actor_pubkey: bytes
    signature: bytes

    def encode(self) -> bytes:
        if len(self.h_target) != 32 or len(self.h_scope_ctx) != 32 or len(self.actor_pubkey) != 32 or len(self.signature) != 64:
            raise VarsError("invalid Seal field lengths")
        return b"SEAL" + self.h_target + self.h_scope_ctx + self.actor_pubkey + self.signature

    @property
    def id(self) -> bytes:
        return sha256(self.encode())

    @staticmethod
    def sign(sk: bytes, h_target: bytes, h_scope_ctx: bytes) -> "Seal":
        pk = ed25519_pubkey(sk)
        msg = b"SEAL" + h_target + h_scope_ctx + pk
        sig = ed25519_sign(sk, msg)
        return Seal(h_target=h_target, h_scope_ctx=h_scope_ctx, actor_pubkey=pk, signature=sig)

    @staticmethod
    def decode(raw: bytes) -> "Seal":
        if len(raw) != 164 or raw[:4] != b"SEAL":
            raise VarsError("invalid SEAL length or magic")
        s = Seal(
            h_target=raw[4:36],
            h_scope_ctx=raw[36:68],
            actor_pubkey=raw[68:100],
            signature=raw[100:164],
        )
        if weak_public_key(s.actor_pubkey) or not ed25519_verify(s.actor_pubkey, raw[:100], s.signature):
            raise VarsError("invalid or weak-key Ed25519 signature on SEAL")
        return s


# ---------------------------------------------------------------------------
# §2 Standard Library Schemas
# ---------------------------------------------------------------------------
SCHEMA_SPECS: Dict[str, List[str]] = {
    "axiom": [],
    "contract": ["tier:utf8", "required_comp:root", "expected_outcome:hash", "evaluator_policy:pol1"],
    "computation": [],
    "checkpoint": ["computation_id:root", "credit_total:u64", "spent_total:u64", "peak_size:u64", "kernel_outcome:utf8", "actions:u64"],
    "cycle_witness": ["computation_id:root", "entry_spent:u64", "cycle_actions:u64", "cycle_cost:u64"],
    "decision": ["tier:utf8", "required_comp:root", "expected_outcome:hash", "evaluator_policy:pol1"],
    "question": ["expected_schema:cell", "evaluator_policy:pol1"],
    "acceptance": ["source_scope:utf8", "foreign_scope_cell:cell"],
    "scope": ["admission_policy:pol1", "acceptance_policy:pol1", "rules:wasm"],
    "verdict": ["ckpt_or_witness:cell", "verdict_code:utf8", "verifier_id:utf8"],
    "projection": ["tip:utf8", "rules:wasm", "input:digest", "state:digest", "witness_policy:pol1"],
}


def build_standard_schemas() -> Tuple[Dict[str, Cell], Dict[bytes, bytes]]:
    """Return ({name: schema_cell}, {atom_hash: atom_bytes}) for the 10 standard schemas."""
    atoms: Dict[bytes, bytes] = {}
    schemas: Dict[str, Cell] = {}
    for name, field_specs in SCHEMA_SPECS.items():
        slot_atom = atom_utf8(f"core/schema.{name}")
        h_slot = sha256(slot_atom)
        atoms[h_slot] = slot_atom
        slot_hashes: List[bytes] = []
        for fs in field_specs:
            fa = atom_utf8(fs)
            fh = sha256(fa)
            atoms[fh] = fa
            slot_hashes.append(fh)
        sc = Cell(h_schema=H_META_SCHEMA, h_slot_name=h_slot, h_payload=H_EMPTY, slots=tuple(slot_hashes))
        schemas[name] = sc
    return schemas, atoms


STD_SCHEMAS, STD_SCHEMA_ATOMS = build_standard_schemas()
H_SCHEMA = {name: sc.id for name, sc in STD_SCHEMAS.items()}
STD_SCHEMA_IDS: Set[bytes] = set(H_SCHEMA.values())

KERNEL_BITS = ("accepted", "invalidated", "effective", "retired", "superseded", "active", "stale")


# ---------------------------------------------------------------------------
# §4.4 Projection bundles: what a client without the repository holds and checks
# ---------------------------------------------------------------------------
BUNDLE_FORMAT = "vars-1.projection-bundle@1"


_STANDARD_ARITY = {H_SCHEMA[name]: len(descriptors) for name, descriptors in SCHEMA_SPECS.items()}


def _cell(raw: bytes) -> Cell:
    """A cell a bundle carries. One of a standard schema with another arity is in no history (§1.2), and what reads its
    slots by position would find none there, so it is refused before anything is read of it."""
    c = Cell.decode(raw)
    if len(c.slots) != _STANDARD_ARITY.get(c.h_schema, len(c.slots)):
        raise VarsError("cell arity does not match schema arity")
    return c


def parse_kernel_input(kernel_input: bytes, encoding: str = "v1") -> Dict[str, object]:
    """A kernel input (§4.3) in `encoding` as data: POL1 rosters as key indices, cells in order with their slots,
    edges and references as cell indices, and seals as (target, context, key index, commit). Key bytes are not in the
    input, only their order. A cell's `refs` are the cells its payload and slots name as the rules read them: in v1
    every payload or slot equal to a cell id; in v2 the input's own list (RULES-V2.md §3), each entry checked to name
    an older cell whose id is the value at its position. An input that does not read as one history is refused here, as
    the kernel refuses it: a cell born or a seal made beyond its commit count, an index outside what it lists, an edge to
    a cell not older, a cell of a standard schema with another arity. A reader without the history has no other check
    of it, and whoever signs an input chooses its bytes."""
    def u32(off: int) -> int:
        if off + 4 > len(kernel_input):
            raise VarsError("kernel input truncated")
        return struct.unpack_from("<I", kernel_input, off)[0]

    def take(off: int, n: int) -> bytes:
        if off + n > len(kernel_input):
            raise VarsError("kernel input truncated")
        return kernel_input[off:off + n]

    if encoding not in ("v1", "v2"):
        raise VarsError(f"no kernel input encoding {encoding!r}")
    v2 = encoding == "v2"
    if v2 and u32(0) != KERNEL2_MAGIC:
        raise VarsError("the kernel input is not in the v2 encoding of the rules it names")
    base = 4 if v2 else 0
    commits, n, nk, p = u32(base), u32(base + 4), u32(base + 8), u32(base + 12)
    off = base + 16
    pols: Dict[bytes, Tuple[int, List[int]]] = {}
    for _ in range(p):
        k = u32(off + 36)
        pols[take(off, 32)] = (u32(off + 32), [u32(off + 40 + 4 * j) for j in range(k)])
        if any(x >= nk for x in pols[take(off, 32)][1]):
            raise VarsError("a kernel input's policy names a key outside its keys")
        off += 40 + 4 * k
    cells = []
    for _ in range(n):
        cid, schema, payload = take(off, 32), take(off + 32, 32), take(off + 64, 32)
        off += 160
        origin, birth, k = u32(off), u32(off + 4), u32(off + 8)
        if birth >= commits:
            raise VarsError("a kernel input holds a cell born beyond its commit count")
        if schema in _STANDARD_ARITY and k != _STANDARD_ARITY[schema]:
            raise VarsError("a kernel input holds a cell of a standard schema with another arity")
        off += 12
        slots = [take(off + 32 * j, 32) for j in range(k)]
        off += 32 * k
        if v2:
            off += 8  # the schema mask (mask_lo, mask_hi): the kernel checks it; Pass 3 does not read it
        edges = []
        for _ in range(5):
            m = u32(off)
            edges.append([u32(off + 4 + 4 * j) for j in range(m)])
            if any(x >= len(cells) for x in edges[-1]):
                raise VarsError("a kernel input's edge names a cell not older than its own")
            off += 4 + 4 * m
        cell = {"id": cid, "schema": schema, "payload": payload, "origin": origin, "birth": birth, "slots": slots,
                "relies": edges[0], "attests": edges[1], "edges": edges}
        if v2:
            vals, i = (payload, *slots), len(cells)
            listed = [(u32(off + 4 + 8 * j), u32(off + 8 + 8 * j)) for j in range(u32(off))]
            off += 4 + 8 * len(listed)
            if any(not (q < len(vals) and x < i and vals[q] == cells[x]["id"]) for q, x in listed):
                raise VarsError("a v2 kernel input lists a reference its cell does not hold")
            cell["refs"] = [x for _, x in listed]
        cells.append(cell)
    if not v2:
        pos = {c["id"]: i for i, c in enumerate(cells)}
        for c in cells:
            c["refs"] = [pos[x] for x in (c["payload"], *c["slots"]) if x in pos]
    seals = []
    for j in range(u32(off)):
        seal = tuple(u32(off + 4 + 16 * j + 4 * i) for i in range(4))
        for value, bound, name in ((seal[0], n, "target"), (seal[1], n, "context"), (seal[2], nk, "key")):
            if value >= bound:
                raise VarsError(f"a kernel input's seal names a {name} outside what it lists")
        if seal[3] >= commits:
            raise VarsError("a kernel input holds a seal made beyond its commit count")
        seals.append(seal)
    if off + 4 + 16 * len(seals) != len(kernel_input):
        raise VarsError("kernel input has trailing bytes")
    return {"commits": commits, "pols": pols, "cells": cells, "seals": seals, "encoding": encoding}


def _pass3_tables(ki: Dict[str, object], output: bytes) -> Dict[str, object]:
    """What Pass 3 reads, from a parsed kernel input and the kernel's output alone: the live and Authorized bits, the
    cells that reference each cell, and each cell's endorsers. Endorsers are counted as the lens counts them: every
    admitted seal on a local verdict; on a foreign verdict, seals under a scope of its origin that a live acceptance
    (of it or of a newer cell of its origin that references it, by an edge or by a reference the input's rules read)
    names, by that scope's admission keys."""
    kc, pols, seals = ki["cells"], ki["pols"], ki["seals"]
    n = len(kc)
    if len(output) < 4 + 2 * n:
        raise VarsError("kernel output is shorter than its cell count")
    bit = lambda i, name: bool(output[4 + i] >> KERNEL_BITS.index(name) & 1)
    live = [bit(i, "active") and not bit(i, "stale") for i in range(n)]
    auth = [bool(output[4 + n + i]) for i in range(n)]
    pos = {c["id"]: i for i, c in enumerate(kc)}
    children: List[Set[int]] = [set() for _ in range(n)]
    for u, c in enumerate(kc):
        refs = {v for e in c["edges"] for v in e} | set(c["refs"])
        for v in refs - {u}:
            children[v].add(u)
    # live accepted scopes of foreign cells, newest first (children are newer)
    lacs: List[Set[int]] = [set() for _ in range(n)]
    for u in reversed(range(n)):
        if kc[u]["origin"] == 0 or kc[u]["schema"] == H_META_SCHEMA:
            continue
        for ch in children[u]:
            c = kc[ch]
            if live[ch] and c["schema"] == H_SCHEMA["acceptance"] and auth[ch] and c["payload"] == kc[u]["id"] \
                    and len(c["slots"]) > 1 and c["slots"][1] in pos:
                lacs[u].add(pos[c["slots"][1]])
            if lacs[ch] and kc[ch]["origin"] == kc[u]["origin"]:
                lacs[u] |= lacs[ch]
    signed: Dict[Tuple[int, int], Set[int]] = {}
    on: Dict[int, Set[int]] = {}
    for t, ctx, k, _ in seals:
        signed.setdefault((t, ctx), set()).add(k)
        on.setdefault(t, set()).add(k)

    def adm(sf: int) -> Optional[Tuple[int, List[int]]]:
        c = kc[sf]
        return pols.get(c["slots"][0]) if c["schema"] == H_SCHEMA["scope"] and c["slots"] else None

    def endorsers(w: int) -> Set[int]:
        if kc[w]["origin"] == 0:
            return on.get(w, set())
        out: Set[int] = set()
        for sf in lacs[w]:
            pol = adm(sf)  # the gate admits only acceptances that pin a self-sealed scope, and seals stay
            if pol is None or kc[sf]["origin"] != kc[w]["origin"]:
                continue
            out |= signed.get((w, sf), set()) & set(pol[1])
        return out

    si = struct.unpack_from("<I", output, 0)[0]
    if si >= n:
        raise VarsError("kernel output names a scope outside its input")
    return {"live": live, "auth": auth, "children": children, "endorsers": endorsers, "scope": kc[si]}


def _withdrawn_by(ki: Dict[str, object], t: Dict[str, object], di: int, pk: Set[int]) -> Set[Tuple[bytes, int]]:
    """The (verifier id, policy key) pairs of the live INVALID verdicts on the cell at `di`: the key withdraws its own
    endorsement under that verifier id, and no other key's (§4.2 Pass 3)."""
    kc, live, endorsers = ki["cells"], t["live"], t["endorsers"]
    did = kc[di]["id"]
    return {(kc[b]["slots"][2], k) for b in range(len(kc))
            if live[b] and kc[b]["schema"] == H_SCHEMA["verdict"] and kc[b]["slots"][1] == H_VERDICT_INVALID
            and kc[b]["payload"] == did for k in endorsers(b) & pk}


def pass3_at_tip(ki: Dict[str, object], output: bytes, di: int,
                 blocked_after: Optional[Set[Tuple[bytes, int]]] = None,
                 trace: Optional[Dict[str, object]] = None) -> Tuple[bool, Set[int], int, bytes]:
    """§4.2 Pass 3 for the contract or decision at index `di` (without `required_comp`), from a parsed kernel input
    and the kernel's output alone: whether it is Settled, the key indices that endorse it, the threshold, and the
    policy hash. An INVALID verdict by a policy key withdraws that key's endorsement under its verifier id and no other
    key's; `blocked_after` adds the (verifier id, key index) pairs that such INVALID verdicts recorded after the tip
    withdraw. With `trace`, it is filled with what was counted: `counted` maps each counted verdict's index to the key
    indices that endorse it, `withdrawn_at_tip` holds the pairs INVALID verdicts at the tip withdraw, and
    `withdrawn_after` those added from after it."""
    t = _pass3_tables(ki, output)
    kc, pols, live, children, endorsers = ki["cells"], ki["pols"], t["live"], t["children"], t["endorsers"]
    d = kc[di]
    p = d["slots"][3] if d["slots"][3] != H_EMPTY else t["scope"]["slots"][0]
    if p not in pols:
        raise VarsError("the kernel input lacks the evaluator policy")
    thr, pk = pols[p][0], set(pols[p][1])
    did = d["id"]
    at_tip = _withdrawn_by(ki, t, di, pk)
    withdrawn = at_tip | (blocked_after or set())
    end: Set[int] = set()
    counted: Dict[int, Set[int]] = {}
    for w in children[di]:
        c = kc[w]
        if not live[w] or di not in c["attests"] or c["schema"] != H_SCHEMA["verdict"] or c["payload"] != did:
            continue
        if c["slots"][0] != H_EMPTY or c["slots"][1] != H_ATTESTED:
            continue
        got = {k for k in endorsers(w) & pk if (c["slots"][2], k) not in withdrawn}
        if got:
            counted[w] = got
        end |= got
    if trace is not None:
        trace.update(counted=counted, withdrawn_at_tip=at_tip, withdrawn_after=withdrawn - at_tip)
    return live[di] and len(end) >= thr, end, thr, p


def grounded_at_tip(ki: Dict[str, object], output: bytes, assume_replay: bool = False,
                    withdrawn_after: Optional[Dict[int, Set[Tuple[bytes, int]]]] = None) -> List[bool]:
    """§4.2 Grounded for every cell, from a parsed kernel input and the kernel's output alone: the least fixed point,
    computed from below. A computation's replay needs the repository, so a contract or decision with `required_comp`
    is counted with no witness, or with `assume_replay`, with every live REPLAYED verdict on a live checkpoint or cycle
    witness: the two runs bound the lens's answer from below and above, and where they differ this file cannot tell.
    `withdrawn_after` maps a cell's index to the (verifier id, key index) pairs that INVALID verdicts recorded after the
    tip withdraw from it, as `pass3_at_tip` reads them."""
    t = _pass3_tables(ki, output)
    kc, pols, live, auth, children, endorsers = (ki["cells"], ki["pols"], t["live"], t["auth"], t["children"],
                                                 t["endorsers"])
    n = len(kc)
    judged = (H_SCHEMA["contract"], H_SCHEMA["decision"], H_SCHEMA["question"])
    witnesses: List[Dict[int, Set[int]]] = [{} for _ in range(n)]
    need: List[Optional[int]] = [None] * n  # the threshold of a cell Pass 3 evaluates
    plain = [False] * n  # a cell Settled once live, or once its latch or its witnesses say so
    for i, c in enumerate(kc):
        if not live[i]:
            continue
        if c["schema"] == H_META_SCHEMA or c["schema"] == H_SCHEMA["scope"]:
            plain[i] = auth[i]
        elif c["schema"] == H_SCHEMA["projection"]:
            wp = pols.get(c["slots"][4])
            plain[i] = wp is not None and len(endorsers(i) & set(wp[1])) >= wp[0]
        elif c["schema"] in judged:
            question = c["schema"] == H_SCHEMA["question"]
            p = c["slots"][1 if question else 3]
            p = p if p != H_EMPTY else t["scope"]["slots"][0]
            if p not in pols:
                continue
            thr, pk = pols[p][0], set(pols[p][1])
            need[i] = thr
            gone = _withdrawn_by(ki, t, i, pk) | (withdrawn_after or {}).get(i, set())  # a question reads none of it
            for w in children[i]:
                x = kc[w]
                if not live[w] or i not in x["attests"]:
                    continue
                if question:
                    if x["schema"] == c["slots"][0]:
                        witnesses[i][w] = endorsers(w) & pk
                    continue
                if x["schema"] != H_SCHEMA["verdict"] or x["payload"] != c["id"]:
                    continue
                if c["slots"][1] == H_EMPTY:
                    if x["slots"][0] != H_EMPTY or x["slots"][1] != H_ATTESTED:
                        continue
                elif not assume_replay or x["slots"][1] != H_REPLAYED:
                    continue
                witnesses[i][w] = {k for k in endorsers(w) & pk if (x["slots"][2], k) not in gone}
        else:
            plain[i] = True
    grounded = [False] * n
    changed = True
    while changed:
        changed = False
        for i, c in enumerate(kc):
            if grounded[i] or not live[i] or not all(grounded[g] for g in c["relies"]):
                continue
            if need[i] is not None:
                keys: Set[int] = set()
                for w, ks in witnesses[i].items():
                    if grounded[w]:
                        keys |= ks
                if len(keys) < need[i]:
                    continue
            elif not plain[i]:
                continue
            grounded[i] = True
            changed = True
    return grounded


def kernel_input_order(kernel_input: bytes, encoding: str = "v1") -> List[bytes]:
    """The cell ids of a kernel input (§4.3), in its order; the kernel's output indexes cells by this order."""
    return [c["id"] for c in parse_kernel_input(kernel_input, encoding)["cells"]]

RULES_UNSUPPORTED = ("this verifier interprets only the rules of KNOWN_RULES (v1, v1b, v2): the digests are checked, "
                     "but the kernel input and output are not read as statuses, scope or Pass 3")


def rules_status(rules: bytes) -> Dict[str, object]:
    """Whether a rules identity is one this verifier interprets (`KNOWN_RULES`), and the input encoding it reads."""
    if rules in KNOWN_RULES:
        return {"id": rules.hex(), "status": "known", "encoding": KNOWN_RULES[rules], "reason": None}
    return {"id": rules.hex(), "status": "unsupported", "encoding": None, "reason": RULES_UNSUPPORTED}


def _bundle_atoms(bundle: Dict[str, object]) -> Dict[bytes, bytes]:
    atoms: Dict[bytes, bytes] = {}
    for a in bundle["atoms"]:
        raw = bytes.fromhex(a)
        validate_atom(raw)
        atoms[sha256(raw)] = raw
    return atoms


# A reader's own run of the rules (optional, `--kernel`). Every other check here is Python's standard library; this
# one runs the rules module under Node's WebAssembly, as the host does (§4.3), so a reader who has Node checks the one
# thing a projection's witnesses otherwise vouch for: that the bundle's output is what its rules give its input.
KERNEL_DRIVER = r"""
const chunks = [];
process.stdin.on("data", (c) => chunks.push(c));
process.stdin.on("end", async () => {
  const [mod, inp] = Buffer.concat(chunks).toString().trim().split("\n");
  const { instance } = await WebAssembly.instantiate(Buffer.from(mod, "hex"), {});
  const { memory, reset, alloc, run } = instance.exports;
  const input = Buffer.from(inp, "hex");
  reset();
  const ptr = alloc(input.length);
  new Uint8Array(memory.buffer, ptr, input.length).set(input);
  const out = run(ptr, input.length);
  if (out < 0) { process.stdout.write(`E${out}\n`); return; }
  const n = new DataView(memory.buffer).getUint32(out, true);
  process.stdout.write(Buffer.from(new Uint8Array(memory.buffer, out + 4, n)).toString("hex") + "\n");
});
"""
KERNEL_TIMEOUT = 120.0  # seconds a reader's run of the rules may take before it is reported as not run
# The one reply the driver gives: a refusal code, or the output as lowercase hex, on one line
KERNEL_REPLY = re.compile(rb"(E-[1-9][0-9]{0,9}|(?:[0-9a-f]{2})+)\n")


def run_rules(module: bytes, kernel_input: bytes, timeout: float = KERNEL_TIMEOUT) -> Tuple[str, object]:
    """Run a rules module on one kernel input under Node: ("output", bytes after the length word), ("refusal",
    its negative code), or ("not_run", why) when Node is missing, does not start, fails (a trap included), outlasts
    `timeout` seconds or replies other than the driver does. Not running is a fact about this host, never about the
    input. Node is the binary `node` on PATH, run with an empty environment: inherited startup code (NODE_OPTIONS
    --require, NODE_PATH) would run in the engine beside the module, which its hash does not cover (Codex review of
    PR #24, P24-F1)."""
    node = shutil.which("node")
    if node is None:
        return "not_run", "node is not on PATH"
    try:
        got = subprocess.run([node, "-e", KERNEL_DRIVER], capture_output=True, timeout=timeout, env={},
                             input=(module.hex() + "\n" + kernel_input.hex() + "\n").encode())
    except subprocess.TimeoutExpired:
        return "not_run", f"the run outlasted {timeout:g} s"
    except OSError as e:
        return "not_run", f"node did not start: {e}"[:200]
    if got.returncode != 0:
        why = (got.stderr.decode("utf-8", "replace").strip().splitlines() or ["no output"])[-1]
        return "not_run", f"node failed: {why[:200]}"
    if not KERNEL_REPLY.fullmatch(got.stdout):
        return "not_run", f"node replied other than the driver does: {got.stdout[:80]!r}"
    line = got.stdout[:-1].decode("ascii")
    if line.startswith("E"):
        return "refusal", int(line[1:])
    return "output", bytes.fromhex(line)


def verify_projection(bundle: Dict[str, object], require: Optional[List[bytes]] = None,
                      kernels: Iterable[bytes] = (), timeout: float = KERNEL_TIMEOUT) -> Dict[str, object]:
    """Check a projection bundle with no repository (§4.4).

    Every seal must be a valid Ed25519 seal on this projection; `witnessed` says whether distinct keys of its
    `witness_policy` meet the threshold. With `input` and `output`, both must hash to the projection's digests; if the
    projection names rules of `KNOWN_RULES`, the input is read in their encoding (an input in another is refused), the
    statuses are read by cell id and `scope` is the scope cell at the tip (the scope epoch). A projection naming other
    rules has `rules_status: "unsupported"` and no statuses or scope: its data is not interpreted as known. Any
    inconsistency raises VarsError; too few witnesses is `witnessed: false`.
    This establishes what the named witnesses vouch for at `tip` — not freshness after it, and not Pass 3.

    The witness policy is the projection's own: whoever made it chose it. A reader trusts a projection only for keys
    it chose beforehand; `require` names them, and `required_missing` lists those that did not witness it.

    That the output is what the rules give the input is the witnesses' word, `kernel: "witnessed"`, unless the reader
    supplies the rules module in `kernels` (module bytes; the one used is the one whose SHA-256 is the projection's
    rules, so its identity is the reader's, not the bundle's). Then it is run on the input (`run_rules`): the same
    output is `kernel: "verified_here"`; a refusal or another output raises VarsError; a run that cannot be made
    leaves `kernel: "witnessed"` with the reason in `explain.kernel`."""
    if not isinstance(bundle, dict) or bundle.get("format") != BUNDLE_FORMAT:
        raise VarsError("unknown projection bundle format")
    cell = _cell(bytes.fromhex(bundle["cell"]))
    if cell.h_schema != H_SCHEMA["projection"]:
        raise VarsError("bundle cell is not a projection")
    atoms = _bundle_atoms(bundle)
    try:
        tip = parse_utf8(atoms[cell.slots[0]])
        thr, hvec_h = parse_pol1(atoms[cell.slots[4]])
        keys = parse_hvec(atoms[hvec_h], require_sorted=True)
    except KeyError:
        raise VarsError("bundle lacks the projection's tip or witness policy atoms") from None
    if any(weak_public_key(k) for k in keys) or not 1 <= thr <= len(keys):
        raise VarsError("witness policy is malformed or names a weak key")
    witnesses: Set[bytes] = set()
    contexts: Set[bytes] = set()
    witness_seals: List[Dict[str, object]] = []
    for sh in bundle["seals"]:
        seal = Seal.decode(bytes.fromhex(sh))  # verifies the Ed25519 signature
        if seal.h_target != cell.id:
            raise VarsError("a seal in the bundle names another cell than the projection")
        contexts.add(seal.h_scope_ctx)
        if seal.actor_pubkey in keys:
            witnesses.add(seal.actor_pubkey)
        witness_seals.append({"seal": seal.id.hex(), "key": seal.actor_pubkey.hex(),
                              "context": seal.h_scope_ctx.hex(), "counted": seal.actor_pubkey in keys})
    rules = rules_status(cell.slots[1])
    result: Dict[str, object] = {
        "projection": cell.id.hex(),
        "tip": tip,
        "rules": cell.slots[1].hex(),
        "rules_implemented_here": rules["status"] == "known",
        "rules_status": rules["status"],
        "threshold": thr,
        "witnesses": sorted(k.hex() for k in witnesses),
        "witnessed": len(witnesses) >= thr,
        "seal_contexts": sorted(c.hex() for c in contexts),
        "data_ok": None,
        "scope": None,
        "statuses": None,
        "required_missing": [k.hex() for k in require or [] if k not in witnesses],
        "kernel": None,
    }
    result["explain"] = {
        "rules": rules,
        "witness_policy": {"id": cell.slots[4].hex(), "threshold": thr, "keys": [k.hex() for k in keys]},
        "witness_seals": sorted(witness_seals, key=lambda x: (x["key"], x["seal"])),
        "witnesses_missing": sorted(k.hex() for k in set(keys) - witnesses),
        "scope_epoch": None,
        "kernel": None,
    }
    if "input" in bundle or "output" in bundle:
        kernel_input = bytes.fromhex(bundle.get("input", ""))
        output = bytes.fromhex(bundle.get("output", ""))
        if sha256(kernel_input) != cell.slots[2]:
            raise VarsError("bundle input does not hash to the projection's input digest")
        if sha256(output) != cell.slots[3]:
            raise VarsError("bundle output does not hash to the projection's state digest")
        result["data_ok"] = True
        if rules["status"] != "known":
            return result
        # the reader's own run first, on the raw bytes, before anything of the output is read
        kernel = {"status": "witnessed", "module": None, "reason": "no module of these rules was supplied"}
        module = {sha256(m): m for m in kernels}.get(cell.slots[1])
        if module is not None:
            kernel["module"] = cell.slots[1].hex()
            how, got = run_rules(module, kernel_input, timeout)
            if how == "refusal":
                raise VarsError(f"the projection's rules refuse its input (E{got}): its witnesses vouch for an output "
                                "the rules do not give")
            if how == "output" and got != output:
                raise VarsError("the projection's rules give its input another output than the bundle's")
            if how == "output":
                kernel.update(status="verified_here", reason=None)
            else:
                kernel["reason"] = got
        result["kernel"], result["explain"]["kernel"] = kernel["status"], kernel
        order = kernel_input_order(kernel_input, rules["encoding"])
        n = len(order)
        if len(output) < 4 + n:
            raise VarsError("bundle output is shorter than its cell count")
        si = int.from_bytes(output[:4], "little")
        if si >= n:
            raise VarsError("bundle output names a scope outside its input")
        result["scope"] = order[si].hex()
        result["explain"]["scope_epoch"] = result["scope"]
        result["statuses"] = {
            cid.hex(): {name: bool(output[4 + i] >> b & 1) for b, name in enumerate(KERNEL_BITS)}
            for i, cid in enumerate(order)
        }
    return result


ATTESTATION_FORMAT = "vars-1.attestation-bundle@1"


def verify_attestation(bundle: Dict[str, object], require: Optional[List[bytes]] = None,
                       kernels: Iterable[bytes] = (), timeout: float = KERNEL_TIMEOUT) -> Dict[str, object]:
    """Recompute §4.2 Pass 3 for one contract or decision from a bundle, with no repository.

    `attested`: over the supplied verdicts, ATTESTED verdicts on the cell, sealed by distinct keys of its evaluator
    policy (else the bundled scope's admission policy), meet the threshold; an INVALID verdict withdraws the endorsement
    of the keys that seal it under its verifier id, and no other key's. A supplier can omit verdicts, so on its own this
    is `evidence: "supplied"`.

    With a projection bundle whose tip holds the cell, the projection's kernel input — every cell and verified seal
    at that tip, committed to by its digest — is the evidence: the bundle must supply every verdict on the cell that
    the input holds, and `attested_at_tip` is Pass 3 recomputed from the input and output alone (`pass3_at_tip`,
    local and foreign verdicts as the lens counts them; `evidence: "complete_at_tip"`). `grounded_at_tip` says whether
    what it rests on is settled too: true or false, or None when that turns on a computation's replay, which this file
    cannot run (`grounded_at_tip`; `explain.grounded`), and `grounded_after_tip` the same once the supplied verdicts from
    after the tip are read. `accepted` requires that it is settled and grounded with those verdicts read, and the
    projection witnessed. It says nothing else about the chain after the tip: those verdicts are on this cell, and a
    withdrawal after the tip from a cell it rests on is not in the bundle. Any inconsistency raises VarsError. Decisions that require a computation need replay,
    hence the repository. A projection naming rules outside `KNOWN_RULES` is not read: `rules_status: "unsupported"`,
    and nothing is accepted on it.

    The chain's admission quorum may rotate its roster, so a key that refused a release can be rotated out and
    later releases settle without it. A reader who wants a veto for certain keys pins them: with `require`, each
    must also endorse the cell at the tip and witness the projection, and `required_missing` lists those that
    do not (`explain.required` says why). `kernels` and `timeout` are the projection's (`verify_projection`):
    `kernel` says whether its output was the witnesses' word or checked here."""
    if not isinstance(bundle, dict) or bundle.get("format") != ATTESTATION_FORMAT:
        raise VarsError("unknown attestation bundle format")
    d = _cell(bytes.fromhex(bundle["cell"]))
    if d.h_schema not in (H_SCHEMA["contract"], H_SCHEMA["decision"]):
        raise VarsError("bundle cell is not a contract or decision")
    if d.slots[1] != H_EMPTY:
        raise VarsError("a decision that requires a computation needs replay, hence the repository")
    sc = _cell(bytes.fromhex(bundle["scope"]))
    if sc.h_schema != H_SCHEMA["scope"]:
        raise VarsError("bundle scope is not a scope cell")
    atoms = _bundle_atoms(bundle)
    pol = d.slots[3] if d.slots[3] != H_EMPTY else sc.slots[0]
    try:
        thr, hvec_h = parse_pol1(atoms[pol])
        keys = set(parse_hvec(atoms[hvec_h], require_sorted=True))
    except KeyError:
        raise VarsError("bundle lacks the evaluator policy atoms") from None
    if any(weak_public_key(k) for k in keys) or not 1 <= thr <= len(keys):
        raise VarsError("evaluator policy is malformed or names a weak key")
    verdicts: Dict[bytes, Cell] = {}
    for vh in bundle["verdicts"]:
        w = _cell(bytes.fromhex(vh))
        if w.h_schema != H_SCHEMA["verdict"] or w.h_payload != d.id:
            raise VarsError("a verdict in the bundle does not judge this cell")
        verdicts[w.id] = w
    signers: Dict[bytes, set] = {d.id: set(), **{wid: set() for wid in verdicts}}
    for sh in bundle["seals"]:
        seal = Seal.decode(bytes.fromhex(sh))  # verifies the Ed25519 signature
        if seal.h_target not in signers:
            raise VarsError("a seal in the bundle names an unrelated cell")
        signers[seal.h_target].add(seal.actor_pubkey)
    # An INVALID verdict withdraws its own keys' endorsement under its verifier id, and no other key's
    withdrawn = {(w.slots[2], k) for wid, w in verdicts.items() if w.slots[1] == H_VERDICT_INVALID
                 for k in signers[wid] & keys}
    attests = lambda w: w.h_attests in atoms and d.id in parse_hvec(atoms[w.h_attests], require_sorted=True)
    counted = {wid: {k for k in signers[wid] & keys if (w.slots[2], k) not in withdrawn}
               for wid, w in verdicts.items() if attests(w) and w.slots[0] == H_EMPTY and w.slots[1] == H_ATTESTED}
    endorsers = set().union(*counted.values()) if counted else set()

    def verifier(h: bytes) -> str:
        """A verifier id as text when its atom is supplied, else its hash."""
        try:
            return parse_utf8(atoms[h])
        except (KeyError, VarsError):
            return h.hex()

    def withdrawn_rows(pairs: Iterable[Tuple[bytes, bytes]]) -> List[Dict[str, str]]:
        return sorted(({"verifier": verifier(v), "key": k.hex()} for v, k in pairs),
                      key=lambda x: (x["verifier"], x["key"]))

    def witness_rows(rows: Iterable[Tuple[bytes, bytes, Set[bytes]]]) -> List[Dict[str, object]]:
        return sorted(({"verdict": wid.hex(), "verifier": verifier(vid), "endorsers": sorted(k.hex() for k in ks)}
                       for wid, vid, ks in rows), key=lambda x: x["verdict"])

    result: Dict[str, object] = {
        "cell": d.id.hex(),
        "statement": parse_utf8(atoms[d.h_payload]) if d.h_payload in atoms else None,
        "scope": sc.id.hex(),
        "threshold": thr,
        "policy_keys": sorted(k.hex() for k in keys),
        "authors": sorted(k.hex() for k in signers[d.id]),
        "endorsers": sorted(k.hex() for k in endorsers),
        "attested": len(endorsers) >= thr,
        "evidence": "supplied",
        "tip": None,
        "projection_witnessed": None,
        "attested_at_tip": None,
        "grounded_at_tip": None,
        "active_at_tip": None,
        "accepted": False,
        "rules_status": None,
        "kernel": None,
    }
    explain: Dict[str, object] = {
        "policy": {"id": pol.hex(), "source": "evaluator_policy" if d.slots[3] != H_EMPTY else "scope_admission",
                   "threshold": thr, "keys": sorted(k.hex() for k in keys)},
        "supplied": {
            "counted": witness_rows((wid, verdicts[wid].slots[2], ks) for wid, ks in counted.items() if ks),
            "withdrawn": withdrawn_rows(withdrawn),
        },
        "rules": None,
        "scope_epoch": None,
        "at_tip": None,
        "after_tip": None,
        "grounded": None,
        "required": [{"key": k.hex(), "reasons": ["no projection: a pinned key is checked only at a projection's tip"]}
                     for k in require or []],
        "projection": None,
    }
    result["explain"] = explain
    if require:
        result["required_missing"] = [k.hex() for k in require]
    if "projection" not in bundle:
        return result
    pr = verify_projection(bundle["projection"], kernels=kernels, timeout=timeout)
    if not pr["data_ok"]:
        raise VarsError("the projection in an attestation bundle must carry its input and output")
    result["tip"] = pr["tip"]
    result["projection_witnessed"] = pr["witnessed"]
    result["rules_status"] = pr["rules_status"]
    result["kernel"] = pr["kernel"]
    explain["rules"] = pr["explain"]["rules"]
    explain["projection"] = pr["explain"]
    if pr["rules_status"] != "known":
        for row in explain["required"]:
            row["reasons"] = ["the projection's rules are unsupported: nothing is read at its tip"]
        return result
    ki = parse_kernel_input(bytes.fromhex(bundle["projection"]["input"]), pr["explain"]["rules"]["encoding"])
    kc = ki["cells"]
    pos = {c["id"]: i for i, c in enumerate(kc)}
    explain["scope_epoch"] = pr["scope"]
    if d.id not in pos:
        for row in explain["required"]:
            row["reasons"] = ["the projection's tip predates the cell"]
        return result  # the tip predates the cell
    if bytes.fromhex(pr["scope"]) != sc.id:
        raise VarsError("the bundled scope does not govern the projection's tip")
    at_tip = {c["id"] for c in kc if c["schema"] == H_SCHEMA["verdict"] and c["payload"] == d.id}
    missing = at_tip - set(verdicts)
    if missing:
        raise VarsError(f"the bundle omits {len(missing)} verdict(s) on this cell that the projection's tip holds")
    output = bytes.fromhex(bundle["projection"]["output"])
    trace: Dict[str, object] = {}
    settled, end, t_thr, p = pass3_at_tip(ki, output, pos[d.id], trace=trace)
    if p != pol or t_thr != thr or len(ki["pols"][p][1]) != len(keys):
        raise VarsError("the projection's input disagrees with the bundle on the evaluator policy")
    key_of = dict(zip(ki["pols"][p][1], sorted(keys)))  # both orders are the keys' byte order
    # Verdicts supplied from after the tip withdraw as at the tip: an INVALID by a policy key withdraws that key's
    # endorsement under its verifier id, and Pass 3 is recomputed without them
    index_of = {k: i for i, k in key_of.items()}
    later_blocks = {(w.slots[2], index_of[k]) for wid, w in verdicts.items()
                    if wid not in at_tip and w.slots[1] == H_VERDICT_INVALID for k in signers[wid] & keys}
    now, end_now, trace_now = settled, end, trace
    if later_blocks:
        trace_now = {}
        now, end_now, _, _ = pass3_at_tip(ki, output, pos[d.id], later_blocks, trace=trace_now)
    st = pr["statuses"][d.id.hex()]
    result["evidence"] = "complete_at_tip"
    result["endorsers_at_tip"] = sorted(key_of[k].hex() for k in end)
    result["attested_at_tip"] = settled
    result["active_at_tip"] = st["active"] and not st["stale"]
    result["contradicted_after_tip"] = settled and not now

    def bounds(after: Optional[Dict[int, Set[Tuple[bytes, int]]]]) -> Tuple[Optional[bool], List[bool], List[bool]]:
        lo = grounded_at_tip(ki, output, withdrawn_after=after)
        hi = grounded_at_tip(ki, output, assume_replay=True, withdrawn_after=after)
        return (True if lo[pos[d.id]] else False if not hi[pos[d.id]] else None), lo, hi

    result["grounded_at_tip"] = bounds(None)[0]
    grounded, low, high = bounds({pos[d.id]: later_blocks} if later_blocks else None)
    result["grounded_after_tip"] = grounded
    # What it rests on, along `relies` and through the verdicts that judge what it rests on, that keeps it from Grounded:
    # a client names what it cannot hold, and the cells whose computation it cannot replay
    judges = (H_SCHEMA["contract"], H_SCHEMA["decision"])
    rests, todo = set(), [pos[d.id]]
    while todo:
        i = todo.pop()
        if i not in rests:
            rests.add(i)
            todo += kc[i]["relies"]
            if kc[i]["schema"] in judges:
                todo += [w for w, x in enumerate(kc) if x["schema"] == H_SCHEMA["verdict"] and x["payload"] == kc[i]["id"]
                         and x["slots"][1] != H_VERDICT_INVALID and i in x["attests"]]
    explain["grounded"] = {
        "grounded": grounded,
        "ungrounded": [] if grounded else sorted(kc[i]["id"].hex() for i in rests if not high[i]),
        "needs_replay": [] if grounded else sorted(kc[i]["id"].hex() for i in rests if not low[i] and high[i]
                                                   and kc[i]["schema"] in judges and kc[i]["slots"][1] != H_EMPTY),
    }
    standing = {key_of[k].hex() for k in end_now}
    at_tip_keys = {key_of[k].hex() for k in end}
    rows = lambda tr: witness_rows((kc[w]["id"], kc[w]["slots"][2], {key_of[k] for k in ks})
                                   for w, ks in tr["counted"].items())
    pairs = lambda ps: withdrawn_rows((v, key_of[k]) for v, k in ps)
    explain["at_tip"] = {"counted": rows(trace), "withdrawn": pairs(trace["withdrawn_at_tip"]),
                         "endorsers": sorted(at_tip_keys), "settled": settled}
    explain["after_tip"] = {"withdrawn": pairs(trace_now["withdrawn_after"]),
                            "counted": rows(trace_now), "withdrawn_endorsers": sorted(at_tip_keys - standing)}
    required = []
    for k in require or []:
        reasons = []
        if k.hex() not in at_tip_keys:
            reasons.append("does not endorse the cell at the projection's tip")
        elif k.hex() not in standing:
            reasons.append("its endorsement is withdrawn by an INVALID verdict after the tip")
        if k.hex() not in pr["witnesses"]:
            reasons.append("did not witness the projection")
        required.append({"key": k.hex(), "reasons": reasons})
    explain["required"] = required
    result["required_missing"] = [row["key"] for row in required if row["reasons"]]
    result["accepted"] = bool(now and grounded is True and pr["witnessed"] and not result["required_missing"])
    return result


# ---------------------------------------------------------------------------
# Portable frame attestations (~12 KB) & revindex fraud proofs (`55e769d6488c`)
# ---------------------------------------------------------------------------
REVINDEX_FORMAT = "minds.revindex@1"
FRAME_ATTESTATION_FORMAT = "vars-1.frame-attestation@1"
FRAUD_PROOF_FORMAT = "minds.revindex-fraud@1"
REVINDEX_KINDS = ("attests", "payload", "named", "invalidates", "retires", "supersedes", "seals")
REVINDEX_EVICT = ("invalidates", "retires", "supersedes")
_WHERE = {"cell": "cells", "seal": "seals", "atom": "atoms"}
# what a frame can say stands from its leaf alone: a cell of these schemas is Settled once it is live. A contract, decision,
# question or projection is judged, a scope or an acceptance waits for its quorum: those are the full bundle's to answer.
_FRAME_PLAIN = {H_SCHEMA[n] for n in ("axiom", "computation", "checkpoint", "cycle_witness", "verdict")}


def _revindex_leaf_hash(key: bytes, entry: Dict[str, List[bytes]]) -> bytes:
    buf = bytearray(key)
    for k in REVINDEX_KINDS:
        items = entry[k]
        if len(items) > 0xFFFF:
            raise VarsError("revindex leaf count overflows uint16")
        buf += struct.pack(">H", len(items)) + b"".join(items)
    return sha256(b"\x00" + bytes(buf))


def _size(v: object, what: str) -> int:
    """A count of leaves: within MAX_INT, as every number of the protocol, so that no reader rounds or cuts it."""
    if not isinstance(v, int) or isinstance(v, bool) or not 0 <= v <= MAX_INT:
        raise VarsError(f"{what} must be a non-negative integer of at most 2^53-1")
    return v


def _flag(v: object, what: str) -> bool:
    """A yes or no is `true` or `false`: what else counts as yes differs between languages, an empty list first."""
    if not isinstance(v, bool):
        raise VarsError(f"{what} must be true or false")
    return v


def _verify_revindex_path(root: bytes, size: int, index: int, leaf: bytes, path: List[bytes]) -> bool:
    if not (isinstance(index, int) and not isinstance(index, bool) and 0 <= index < size):
        return False
    fn, sn, r = index, size - 1, leaf
    for p in path:
        if len(p) != 32 or sn == 0:
            return False
        if (fn & 1) or fn == sn:
            r = sha256(b"\x01" + p + r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = sha256(b"\x01" + r + p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


def _hex32(text: object, what: str) -> bytes:
    if not isinstance(text, str) or len(text) != 64:
        raise VarsError(f"{what} must be a 64-hex string")
    raw = bytes.fromhex(text)
    if len(raw) != 32:
        raise VarsError(f"{what} must be a 64-hex string")
    return raw


def _hex64(text: object, what: str) -> bytes:
    if not isinstance(text, str) or len(text) != 128:
        raise VarsError(f"{what} must be a 128-hex string")
    raw = bytes.fromhex(text)
    if len(raw) != 64:
        raise VarsError(f"{what} must be a 128-hex string")
    return raw


REVINDEX_SEAL_DOMAIN = b"REVINDEX"


def revindex_root_message(root_hex: str, size: int, tip: str) -> bytes:
    """Canonical bytes signed to bind a `minds.revindex@1` root and leaf count to a tip commit."""
    _size(size, "revindex size")
    if not isinstance(tip, str) or len(tip) != 40:
        raise VarsError("revindex tip must be a 40-hex commit id")
    tip_bytes = bytes.fromhex(tip)
    if len(tip_bytes) != 20:
        raise VarsError("revindex tip must be a 40-hex commit id")
    return REVINDEX_SEAL_DOMAIN + _hex32(root_hex, "revindex root") + struct.pack(">Q", size) + tip_bytes


def sign_revindex_root(sk: bytes, root_hex: str, size: int, tip: str) -> Dict[str, str]:
    """Sign a revindex root commitment with Ed25519 secret key `sk`."""
    return {
        "key": ed25519_pubkey(sk).hex(),
        "sig": ed25519_sign(sk, revindex_root_message(root_hex, size, tip)).hex(),
    }


def _decode_revindex_frame(part: Dict[str, object], decision_hex: str, grounded: bool = False) -> Tuple[Dict[str, object], dict]:
    if not isinstance(part, dict) or part.get("format") != REVINDEX_FORMAT:
        raise VarsError("unknown revindex format")
    root = _hex32(part.get("root"), "revindex root")
    size = _size(part.get("size"), "revindex size")
    d = _hex32(decision_hex, "decision id")
    leaves: Dict[bytes, Dict[str, List[bytes]]] = {}
    for lf in part["leaves"]:
        if not isinstance(lf, dict):
            raise VarsError("revindex leaf must be an object")
        key = _hex32(lf.get("key"), "revindex leaf key")
        entry = {k: [_hex32(x, f"revindex leaf {k}") for x in lf[k]] for k in REVINDEX_KINDS}
        idx = lf.get("index")
        path = [_hex32(p, "revindex path node") for p in lf["path"]]
        if not _verify_revindex_path(root, size, idx, _revindex_leaf_hash(key, entry), path):
            raise VarsError(f"the leaf of {key.hex()[:12]} does not lead to the root")
        leaves[key] = entry
    cells: Dict[bytes, Cell] = {}
    for ch in part["cells"]:
        c = _cell(bytes.fromhex(ch))
        cells[c.id] = c
    atoms: Dict[bytes, bytes] = {}
    for ah in part["atoms"]:
        raw = bytes.fromhex(ah)
        validate_atom(raw)
        atoms[sha256(raw)] = raw
    seals: Dict[bytes, Seal] = {}
    for sh in part["seals"]:
        s = Seal.decode(bytes.fromhex(sh))
        seals[s.id] = s

    def leaf(v: bytes) -> Dict[str, List[bytes]]:
        if v not in leaves:
            raise VarsError(f"no leaf for {v.hex()[:12]}")
        return leaves[v]

    def cell(v: bytes) -> Cell:
        if v not in cells:
            raise VarsError(f"no cell {v.hex()[:12]}")
        return cells[v]

    def hv(h: bytes) -> List[bytes]:
        if h == H_EMPTY:
            return []
        if h not in atoms:
            raise VarsError(f"no atom {h.hex()[:12]}")
        return parse_hvec(atoms[h], require_sorted=True)

    # sets are walked in the order of their ids: what is missing first is then one answer, in every reader and run
    def judges_of(v: bytes) -> Tuple[Set[bytes], Set[bytes]]:
        direct = set(leaf(v)["attests"]) | set(leaf(v)["payload"])
        named: Set[bytes] = set()
        for w in sorted(direct):
            wc = cell(w)
            if wc.h_schema == H_SCHEMA["verdict"] and wc.slots[0] != H_EMPTY:
                named.add(wc.slots[0])
        return direct | {b for n in sorted(named) for b in leaf(n)["named"]}, {n for n in named if n in cells}

    def down(roots: Iterable[bytes]) -> Set[bytes]:
        out, todo = set(roots), sorted(roots)
        while todo:
            for r in hv(cell(todo.pop()).h_relies):
                if r not in out:
                    out.add(r)
                    todo.append(r)
        return out

    is_evaluated = lambda c: c.h_schema in (H_SCHEMA["contract"], H_SCHEMA["decision"], H_SCHEMA["question"])
    own = lambda c: c.slots[1] if c.h_schema == H_SCHEMA["question"] else c.slots[3]
    into = lambda x: {y for k in REVINDEX_EVICT for y in leaf(x)[k]}

    if not is_evaluated(cell(d)):
        raise VarsError("the revindex frame's decision is not a contract, decision or question")
    judges, named = judges_of(d)
    ev: Set[bytes] = {d}
    read = down({d} | judges | named)
    while grounded:
        more = {v for v in sorted(read) if is_evaluated(cell(v))} - ev
        if not more:
            break
        ev |= more
        for v in sorted(more):
            j, n = judges_of(v)
            judges |= j
            named |= n
        read = down(read | judges | named)
    guard, todo = set(read), sorted(read)
    while todo:
        x = todo.pop()
        for y in sorted(into(x) | set(hv(cell(x).h_supersedes))):
            if y not in guard:
                guard.add(y)
                todo.append(y)
    sources = {w for x in sorted(guard) for w in into(x)}
    latching = {x for x in sorted(guard) if cell(x).h_schema in (H_META_SCHEMA, H_SCHEMA["acceptance"], H_SCHEMA["scope"])}
    watch = judges | sources | latching
    on_watch = {s for w in sorted(watch) for s in leaf(w)["seals"]}
    if not on_watch <= set(seals):
        raise VarsError("a seal on a watched cell is not in the revindex frame")
    summary = {
        "decision": d.hex(),
        "grounded": bool(grounded),
        "root": root.hex(),
        "size": size,
        "read": [x.hex() for x in sorted(read)],
        "guard": [x.hex() for x in sorted(guard)],
        "judges": [x.hex() for x in sorted(judges)],
        "named": [x.hex() for x in sorted(named)],
        "sources": [x.hex() for x in sorted(sources)],
        "evaluated": [x.hex() for x in sorted(ev)],
        "watch": [x.hex() for x in sorted(watch)],
        "fallback": [v.hex() for v in sorted(ev) if own(cell(v)) == H_EMPTY],
        "seals": [x.hex() for x in sorted(on_watch)],
    }
    return summary, {"d": d, "leaves": leaves, "cells": cells, "atoms": atoms, "seals": seals}


def verify_revindex_frame(part: Dict[str, object], decision_hex: str, grounded: bool = False) -> Dict[str, object]:
    """Verify a closed-world `minds.revindex@1` frame against its Merkle root and decode its frame sets."""
    return _decode_revindex_frame(part, decision_hex, grounded=grounded)[0]


def verify_frame_attestation(bundle: Dict[str, object], require: Optional[List[bytes]] = None,
                             kernels: Iterable[bytes] = (), timeout: float = KERNEL_TIMEOUT) -> Dict[str, object]:
    """Verify a compact portable `vars-1.frame-attestation@1` (~60 KB) without input/output dumps.

    Of what the store held at the projection's tip, a frame says yes only where the full attestation bundle would
    (`verify_attestation`). It is of that tip: a full bundle exported later also carries the verdicts filed since, and
    a withdrawal among them (`contradicted_after_tip`) no frame shows, so for the present ask again. It leaves to the
    bundle what it cannot see: `not_clean` lists why `clean_cone` is false. The decision and each counted verdict,
    with everything they rest on, must be local to the scope the projection's own name says, have no edge that evicts
    them, and, but for the decision itself, be of a schema that nobody judges; a verdict that rests on the decision it
    endorses lends it no ground, so its key is not counted. A decision that names no policy of its own reads the scope
    in force, which a frame does not show, so it is not answered here. `epoch` and the scope cells are the maker's
    word: they can only leave an endorsement out. A withdrawal counts under whatever scope it was sealed, so a shorter
    list of scopes hides none."""
    if not isinstance(bundle, dict) or bundle.get("format") != FRAME_ATTESTATION_FORMAT:
        raise VarsError("unknown frame attestation bundle format")
    tip = bundle.get("tip")
    if not isinstance(tip, str) or len(tip) != 40:
        raise VarsError("frame attestation tip must be a 40-hex commit id")
    bytes.fromhex(tip)
    if not isinstance(bundle.get("scope"), str) or not bundle["scope"]:
        raise VarsError("frame attestation scope must be a non-empty string")
    epoch = _hex32(bundle.get("epoch"), "frame epoch")
    rules_id = _hex32(bundle.get("rules"), "frame rules")
    rev_part = bundle["revindex"]
    if not isinstance(rev_part, dict) or rev_part.get("tip") != tip:
        raise VarsError("revindex tip disagrees with frame attestation tip")
    rev, ctx = _decode_revindex_frame(rev_part, bundle["decision"], grounded=_flag(bundle.get("grounded", False), "frame grounded"))
    d_id, leaves, cells, atoms, seals = ctx["d"], ctx["leaves"], ctx["cells"], ctx["atoms"], ctx["seals"]
    for ah in bundle["extra_atoms"]:
        raw = bytes.fromhex(ah)
        validate_atom(raw)
        atoms[sha256(raw)] = raw
    scopes = [_cell(bytes.fromhex(sh)) for sh in bundle["scopes"]]
    if not scopes or scopes[0].id != epoch:
        raise VarsError("frame scopes must start at the governing epoch")
    rosters: Dict[bytes, Set[bytes]] = {}
    for idx_sc, sc in enumerate(scopes):
        if sc.h_schema != H_SCHEMA["scope"]:
            raise VarsError("frame scope cell is malformed")
        if idx_sc > 0:
            prev_sc = scopes[idx_sc - 1]
            if prev_sc.h_supersedes == H_EMPTY or prev_sc.h_supersedes not in atoms \
                    or sc.id not in parse_hvec(atoms[prev_sc.h_supersedes], require_sorted=True):
                raise VarsError("frame scope chain is broken")
        try:
            sthr, skh = parse_pol1(atoms[sc.slots[0]])
            skeys = set(parse_hvec(atoms[skh], require_sorted=True))
        except KeyError:
            raise VarsError("frame lacks scope admission policy atoms") from None
        if any(weak_public_key(k) for k in skeys) or not 1 <= sthr <= len(skeys):
            raise VarsError("scope admission policy is malformed or names a weak key")
        rosters[sc.id] = skeys
    if scopes[0].slots[2] != rules_id:
        raise VarsError("governing scope rules disagree with frame attestation rules")
    d = cells[d_id]
    if d.h_schema not in (H_SCHEMA["contract"], H_SCHEMA["decision"]):
        raise VarsError("frame decision cell is not a contract or decision")
    if d.slots[1] != H_EMPTY:
        raise VarsError("a decision that requires a computation needs replay, hence the repository")
    pol = d.slots[3] if d.slots[3] != H_EMPTY else scopes[0].slots[0]
    try:
        thr, hvec_h = parse_pol1(atoms[pol])
        keys = set(parse_hvec(atoms[hvec_h], require_sorted=True))
    except KeyError:
        raise VarsError("frame lacks the evaluator policy atoms") from None
    if any(weak_public_key(k) for k in keys) or not 1 <= thr <= len(keys):
        raise VarsError("evaluator policy is malformed or names a weak key")

    verdicts = {cid: c for cid, c in cells.items() if c.h_schema == H_SCHEMA["verdict"] and c.h_payload == d_id}
    signers: Dict[bytes, Set[bytes]] = {wid: set() for wid in verdicts}
    for s in seals.values():
        w = verdicts.get(s.h_target)
        if w is not None and (w.slots[1] == H_VERDICT_INVALID or s.actor_pubkey in rosters.get(s.h_scope_ctx, set())):
            signers[s.h_target].add(s.actor_pubkey)
    withdrawn = {(w.slots[2], k) for wid, w in verdicts.items() if w.slots[1] == H_VERDICT_INVALID
                 for k in signers[wid] & keys}
    attests = lambda w: w.h_attests in atoms and d_id in parse_hvec(atoms[w.h_attests], require_sorted=True)
    counted = {wid: {k for k in signers[wid] & keys if (w.slots[2], k) not in withdrawn}
               for wid, w in verdicts.items() if attests(w) and w.slots[0] == H_EMPTY and w.slots[1] == H_ATTESTED}
    endorsers = set().union(*counted.values()) if counted else set()

    def named_in(c: Cell) -> Optional[str]:
        """The scope a cell's name says it is of; None when the frame does not carry the name."""
        return parse_utf8(atoms[c.h_slot_name]).split("/", 1)[0] if c.h_slot_name in atoms else None

    not_clean: Set[str] = set()

    def clean(root_id: bytes) -> bool:
        """Whether the cell and everything it rests on stands by what the frame shows; why not goes to `not_clean`."""
        seen, todo, why = set(), [root_id], set()
        while todo:
            cur = todo.pop()
            if cur in seen:
                continue
            seen.add(cur)
            c = cells[cur]
            if any(leaves[cur][k] for k in REVINDEX_EVICT):
                why.add(f"{cur.hex()} evicted")
            if named_in(c) != bundle["scope"]:
                why.add(f"{cur.hex()} not shown to be local")
            if cur != root_id and c.h_schema not in _FRAME_PLAIN:  # the decision too, under a verdict that rests on it
                why.add(f"{cur.hex()} needs the full bundle")
            if c.h_relies != H_EMPTY:
                todo.extend(parse_hvec(atoms[c.h_relies], require_sorted=True))
        not_clean.update(why)
        return not why

    clean_endorsers = set().union(*(ks for wid, ks in counted.items() if ks and clean(wid))) if counted else set()
    if d.slots[3] == H_EMPTY:
        not_clean.add(f"{d_id.hex()} reads the scope in force: needs the full bundle")
    clean_cone = clean(d_id) and d.slots[3] != H_EMPTY and len(clean_endorsers) >= thr

    root_seals_raw = bundle.get("root_seals")
    if root_seals_raw is None:
        root_seals_raw = []
    if not isinstance(root_seals_raw, list):
        raise VarsError("frame root_seals must be a list")
    root_msg = revindex_root_message(rev["root"], rev["size"], tip)
    root_signers_set: Set[str] = set()
    for rs in root_seals_raw:
        if not isinstance(rs, dict):
            raise VarsError("frame root seal must be an object")
        pk = _hex32(rs.get("key"), "root seal key")
        sig = _hex64(rs.get("sig"), "root seal signature")
        if not ed25519_verify(pk, root_msg, sig):
            raise VarsError("revindex root seal signature invalid")
        root_signers_set.add(pk.hex())

    projection_witnessed = None
    witnesses: List[str] = []
    proj_thr: Optional[int] = None
    if "projection" in bundle and bundle["projection"] is not None:
        pb = bundle["projection"]
        if not isinstance(pb, dict):
            raise VarsError("frame projection must be an object")
        pr = verify_projection(pb, kernels=kernels, timeout=timeout)
        if pr["tip"] != tip or pr["rules"] != rules_id.hex():
            raise VarsError("frame projection disagrees with frame tip or rules")
        if named_in(_cell(bytes.fromhex(pb["cell"]))) != bundle["scope"]:
            raise VarsError("frame projection is not shown to be of the frame's scope")
        projection_witnessed = pr["witnessed"]
        witnesses = pr["witnesses"]
        proj_thr = pr["threshold"]

    end_hex = sorted(k.hex() for k in endorsers)
    clean_hex = {k.hex() for k in clean_endorsers}
    witness_set = set(witnesses)
    req_missing_frame = [kh for k in (require or []) for kh in (k.hex(),)
                         if kh not in clean_hex or (projection_witnessed is not True) or kh not in witness_set]
    req_missing_root = [kh for k in (require or []) for kh in (k.hex(),) if kh not in root_signers_set]
    req_missing = sorted(set(req_missing_frame) | set(req_missing_root))
    root_signed = bool(projection_witnessed is True and proj_thr is not None
                       and len(root_signers_set & witness_set) >= proj_thr and not req_missing_root)
    accepted_unless_refuted = bool(len(endorsers) >= thr and clean_cone
                                   and projection_witnessed is True and not req_missing_frame)

    def verifier(h: bytes) -> str:
        try:
            return parse_utf8(atoms[h])
        except (KeyError, VarsError):
            return h.hex()

    return {
        "format": FRAME_ATTESTATION_FORMAT,
        "decision": d_id.hex(),
        "statement": parse_utf8(atoms[d.h_payload]) if d.h_payload in atoms else None,
        "scope": bundle["scope"],
        "tip": tip,
        "epoch": epoch.hex(),
        "rules": rules_id.hex(),
        "revindex_root": rev["root"],
        "revindex_size": rev["size"],
        "root_signers": sorted(root_signers_set),
        "root_signed": root_signed,
        "frame_cells": len(rev["guard"]),
        "frame_leaves": len(rev_part["leaves"]),
        "threshold": thr,
        "policy_keys": sorted(k.hex() for k in keys),
        "endorsers": end_hex,
        "withdrawn": sorted(({"verifier": verifier(v), "key": k.hex()} for v, k in withdrawn),
                            key=lambda x: (x["verifier"], x["key"])),
        "attested": len(endorsers) >= thr,
        "clean_cone": clean_cone,
        "not_clean": sorted(not_clean),
        "projection_witnessed": projection_witnessed,
        "witnesses": witnesses,
        "required_missing": req_missing,
        "accepted_unless_refuted": accepted_unless_refuted,
        "accepted": bool(accepted_unless_refuted and root_signed),
    }


def _git_id(kind: str, raw: bytes) -> bytes:
    return hashlib.sha1(f"{kind} {len(raw)}\0".encode() + raw).digest()


def _git_tree_entry(raw: bytes, name: str) -> Optional[bytes]:
    i, want = 0, name.encode()
    while i < len(raw):
        sp = raw.index(b" ", i)
        nul = raw.index(b"\0", i)
        if raw[sp + 1:nul] == want:
            return raw[nul + 1:nul + 21]
        i = nul + 21
    return None


def _verify_git_object(tip: str, proof: Dict[str, object]) -> Optional[bytes]:
    commit = bytes.fromhex(proof["commit"])
    if _git_id("commit", commit).hex() != tip or len(commit) < 46 or not commit.startswith(b"tree ") or commit[45:46] != b"\n":
        raise ValueError("the commit is not the tip")
    h = proof.get("id")
    if not isinstance(h, str) or len(h) != 64 or not isinstance(proof.get("where"), str) or proof["where"] not in _WHERE:
        raise ValueError("git object proof id or kind is malformed")
    trees = [bytes.fromhex(t) for t in proof["trees"]]
    cur = bytes.fromhex(commit[5:45].decode())
    names = ("cas", _WHERE[proof["where"]], h[:2], h[2:])
    for i, name in enumerate(names):
        if i >= len(trees) or _git_id("tree", trees[i]) != cur:
            raise ValueError(f"tree {i} does not chain")
        nxt = _git_tree_entry(trees[i], name)
        if nxt is None:
            if i != len(trees) - 1 or "object" in proof:
                raise ValueError("an absence must end the path")
            return None
        cur = nxt
    if len(trees) != len(names) or "object" not in proof:
        raise ValueError("the path ends without its object")
    obj = bytes.fromhex(proof["object"])
    if _git_id("blob", obj) != cur or sha256(obj).hex() != h:
        raise ValueError("the object is not the one named")
    return obj


def judge_portable(bundle: Dict[str, object], require: Optional[List[bytes]] = None,
                   kernels: Iterable[bytes] = (), timeout: float = KERNEL_TIMEOUT) -> Dict[str, object]:
    """Refute a lying revindex root offline using one git-Merkle object proof and no store."""
    if not isinstance(bundle, dict) or bundle.get("format") != FRAUD_PROOF_FORMAT:
        raise VarsError("unknown revindex fraud proof format")
    tip = bundle.get("tip")
    if not isinstance(tip, str) or len(tip) != 40:
        raise VarsError("fraud proof tip must be a 40-hex commit id")
    bytes.fromhex(tip)
    root = _hex32(bundle.get("root"), "fraud proof root")
    size = _size(bundle.get("size"), "fraud proof size")
    fraud = bundle["fraud"]
    if not isinstance(fraud, dict):
        raise VarsError("fraud payload must be an object")
    lf, k, oid = fraud["leaf"], fraud["kind"], _hex32(fraud.get("id"), "fraud object id")
    if k not in REVINDEX_KINDS:
        raise VarsError(f"unknown revindex kind: {k}" if isinstance(k, str) else "a revindex kind is a string")
    omits = _flag(fraud["omits"], "fraud omits")
    if not isinstance(lf, dict):
        raise VarsError("fraud leaf must be an object")
    if not isinstance(fraud["proofs"], list) or not all(isinstance(p, dict) for p in fraud["proofs"]):
        raise VarsError("fraud proofs must be a list of objects")
    key = _hex32(lf.get("key"), "fraud leaf key")
    entry = {kk: [_hex32(x, f"fraud leaf {kk}") for x in lf[kk]] for kk in REVINDEX_KINDS}
    refuted = False
    if _verify_revindex_path(root, size, lf["index"], _revindex_leaf_hash(key, entry),
                             [_hex32(p, "fraud leaf path") for p in lf["path"]]):
        try:
            shown = {(p["where"], p["id"]): _verify_git_object(tip, p) for p in fraud["proofs"]}
            where = "seal" if k == "seals" else "cell"
            if (where, oid.hex()) in shown:
                obj = shown[(where, oid.hex())]
                if obj is None:
                    points = False
                elif where == "seal":
                    points = Seal.decode(obj).h_target == key
                else:
                    c = _cell(obj)
                    if k == "payload":
                        points = c.h_schema == H_SCHEMA["verdict"] and c.h_payload == key
                    elif k == "named":
                        points = c.h_schema == H_SCHEMA["verdict"] and c.slots[0] == key
                    else:
                        h = getattr(c, "h_" + k)
                        if h == H_EMPTY:
                            points = False
                        elif shown.get(("atom", h.hex())) is None:
                            points = None
                        else:
                            points = key in parse_hvec(shown[("atom", h.hex())], require_sorted=True)
                if points is not None:
                    refuted = (oid not in entry[k] and points) if omits else (oid in entry[k] and not points)
        except (VarsError, ValueError, KeyError, IndexError, UnicodeDecodeError):
            refuted = False
    return {
        "format": FRAUD_PROOF_FORMAT,
        "tip": tip,
        "root": root.hex(),
        "size": size,
        "kind": k,
        "id": oid.hex(),
        "omits": omits,
        "refuted": bool(refuted),
    }


def _genesis(ki: Dict[str, object]) -> bytes:
    """The scope cell a kernel input's chain began with: what names the chain, whatever its scope is called."""
    first = [c["id"] for c in ki["cells"] if c["origin"] == 0 and c["schema"] == H_SCHEMA["scope"] and c["birth"] == 0]
    if len(first) != 1:
        raise VarsError("a kernel input without one genesis scope cell")
    return first[0]


def compare_histories(a: Dict[str, object], b: Dict[str, object]) -> Tuple[str, Optional[int]]:
    """How two parsed kernel inputs stand (§4.4 One history): `unrelated` (another genesis), `same`, `extends` (`b`
    extends `a`), `behind` (`a` extends `b`) or `forked`, and the first commit at which a fork shows when the facts name
    one. A chain's input at an earlier tip is its input at a later one below that tip's commit count: every cell with
    its birth and every seal with its commit. Cell order is no prefix, and a key index shifts when a key joins, so keys
    are compared through the rosters both hold: a policy with one id has one list of keys, in byte order. Rosters that
    pair one key with two contradict each other: that is a fork, and no key is compared, so a commit is named only by
    what the two inputs do say. The answer does not depend on which of the two is given first."""
    if _genesis(a) != _genesis(b):
        return "unrelated", None
    short, long_ = (a, b) if a["commits"] <= b["commits"] else (b, a)
    n = short["commits"]
    cells = lambda ki: {(c["id"], c["birth"]) for c in ki["cells"] if c["birth"] < n}
    both = [(short["pols"][p], long_["pols"][p]) for p in short["pols"] if p in long_["pols"]]
    pairs = {xy for (_, ks), (_, lks) in both for xy in zip(ks, lks)}
    one = all(len(ks) == len(lks) for (_, ks), (_, lks) in both) and len({x for x, _ in pairs}) == len(pairs) == len({y for _, y in pairs})
    to_long = dict(pairs) if one else {}
    consistent = one and all(x[0] == y[0] for x, y in both) and len(both) == len(short["pols"]) \
        and (a["commits"] != b["commits"] or len(both) == len(long_["pols"]))

    def seals(ki: Dict[str, object], key_of) -> Counter:
        ids = [c["id"] for c in ki["cells"]]
        return Counter((ids[t], ids[ctx], key_of(k), com) for t, ctx, k, com in ki["seals"] if com < n)

    cs, cl = cells(short), cells(long_)
    ss, sl = seals(short, to_long.get), seals(long_, {y: y for y in to_long.values()}.get)
    if cs != cl or ss != sl or not consistent:
        at = [b for _, b in cs ^ cl] + [k[3] for k in (ss - sl) + (sl - ss)]
        return "forked", min(at) if at else None
    if a["commits"] == b["commits"]:
        return "same", None
    return ("extends", None) if a["commits"] < b["commits"] else ("behind", None)


def compare_projections(a: Dict[str, object], b: Dict[str, object]) -> Dict[str, object]:
    """Two projection bundles, or attestation bundles that carry one, read together with no repository (§4.4 One
    history). `equivocation` is true when their histories fork and a key sealed both: both seals verify, each seal's
    target is a projection whose digest is its input's, and so the result is a proof anyone can recheck from the two
    bundles alone, with no trust in whoever brought them. What it does not say: a fork that has not yet passed the shorter
    side's commit count, or differs only in empty commits, reads as one history."""
    sides = []
    for bundle in (a, b):
        if not isinstance(bundle, dict):
            raise VarsError("a bundle is a JSON object")
        pb = bundle.get("projection") if bundle.get("format") == ATTESTATION_FORMAT else bundle
        if not isinstance(pb, dict):
            raise VarsError("an attestation bundle without a projection says nothing of a history")
        r = verify_projection(pb)
        if not r["data_ok"]:
            raise VarsError("a projection bundle without its input and output says nothing of a history")
        if r["rules_status"] != "known":
            raise VarsError("a projection whose rules this verifier does not read says nothing of a history")
        ki = parse_kernel_input(bytes.fromhex(pb["input"]), r["explain"]["rules"]["encoding"])
        sides.append((r, ki, {row["key"] for row in r["explain"]["witness_seals"]}, pb))
    (ra, ka, sa, pa), (rb, kb, sb, pb) = sides
    relation, first = compare_histories(ka, kb)
    if relation == "same" and (ra["tip"] != rb["tip"] or (ka["encoding"] == kb["encoding"] and pa["input"] != pb["input"])
                               or (ra["rules"] == rb["rules"] and pa["input"] == pb["input"] and pa["output"] != pb["output"])):
        # One count has one tip, one tip one input, and one input under one rules one output: the difference is in no
        # fact compared, and it still is not one history
        relation = "forked"
    sealed_both = sorted(sa & sb)
    pol_a, pol_b = ra["explain"]["witness_policy"], rb["explain"]["witness_policy"]
    same_policy = pol_a["id"] == pol_b["id"]
    both_witnessed = ra["witnessed"] and rb["witnessed"]
    view = lambda r, ki: {"projection": r["projection"], "tip": r["tip"], "commits": ki["commits"],
                          "witnessed": r["witnessed"], "witnesses": r["witnesses"]}
    return {
        "relation": relation,
        "first_difference": first,
        "chain": _genesis(ka).hex() if relation != "unrelated" else None,
        "a": view(ra, ka),
        "b": view(rb, kb),
        "sealed_both": sealed_both if relation == "forked" else [],
        "equivocation": relation == "forked" and bool(sealed_both),
        "same_witness_policy": same_policy,
        "witnessed_both": sorted(set(ra["witnesses"]) & set(rb["witnesses"])) if relation == "forked" else [],
        # what `quorum_overlap` promises of the keys that witnessed both: only of one policy, and only if both met it
        "overlap_bound": (max(0, 2 * pol_a["threshold"] - len(pol_a["keys"])) if same_policy and both_witnessed else None),
    }


USAGE = """usage: minds_verify.py COMMAND BUNDLE.json [--require PUBKEY]... [--kernel RULES.wasm]...
       minds_verify.py verify-equivocation|verify-extends BUNDLE.json BUNDLE.json
       minds_verify.py verify-frame|inspect-frame FRAME.json [--require PUBKEY]...
       minds_verify.py judge-fraud FRAUD.json
  verify-projection   exit 0 iff every pinned key witnessed it, its data matches, and its rules are known
  verify-attestation  exit 0 iff it is settled and grounded at a witnessed tip and every pinned key endorsed and
                      witnessed it
  verify-frame        exit 0 iff the ~60 KB frame attestation is attested, clean-cone, witnessed, root-signed,
                      and meets --require; if the revindex root is unsigned, says `accepted_unless_refuted`
                      (never `accepted`) with exit 1
  inspect-frame       exit 0 iff the root-signed frame attestation is accepted under its own policy (no trust claimed)
  judge-fraud         exit 0 iff the portable revindex fraud proof refutes the claimed Merkle root
  inspect-projection  exit 0 iff it is consistent and witnessed under its own policy (no trust claimed)
  inspect-attestation exit 0 iff it is accepted under the bundle's own scope policy (no trust claimed); its result
                      says `accepted_under_own_policy`, never `accepted`, the word of verify-attestation
  verify-equivocation exit 0 iff the two bundles' histories fork and a key sealed both: a proof by itself, no pins;
                      exit 4 for a fork no key sealed both of, which names no one; exit 1 for no fork
  verify-extends      exit 0 iff the second bundle's history is the first's or extends it: run it on the last bundle
                      you accepted and a new one, and verify the new one for the keys you trust as well
A bundle must read one way: one that is not UTF-8 JSON, or whose object names a key twice, is refused.
verify-* needs at least one --require: a bundle's own policy was chosen by whoever made it, not by the reader.
Exit 0 or 1 is the verdict; 2 a refusal of the bundle or the command line; 3 an error of this file, never a verdict.
--kernel runs the projection's rules module on its input under Node (the file whose SHA-256 is its rules), so the
output is checked here, not taken on its witnesses' word; then every command also needs `kernel: verified_here`."""


MAX_NESTING = 64  # the deepest a bundle's lists and objects may stand in one another; a real one stands 4 deep
_NESTING = re.compile(r'"[^"\\]*(?:\\.?[^"\\]*)*"?|[\[{\]}]', re.DOTALL)


def nesting(text: str) -> int:
    """How deep the lists and objects of the JSON `text` stand in one another, read without recursion."""
    depth = deepest = 0
    for m in _NESTING.finditer(text):
        if m.group() in ("[", "{"):
            depth += 1
            deepest = max(deepest, depth)
        elif m.group() in ("]", "}"):
            depth -= 1
    return deepest


def read_bundle(raw: bytes) -> object:
    """The bundle in `raw`, read one way only: an object that names a key twice has two readings (Python keeps the
    last value, other readers the first), so it is refused rather than read by one convention; so are NaN, Infinity
    and -Infinity, which Python's json reads and JSON does not have. One nested deeper than MAX_NESTING is refused too:
    how deep a reader can go is its interpreter's, and a bundle one reads and another crashes on has two readings. So is
    a whole number of more than MAX_DIGITS digits (_whole)."""
    def one_reading(pairs: List[Tuple[str, object]]) -> Dict[str, object]:
        if len({k for k, _ in pairs}) != len(pairs):
            raise VarsError("an object of the bundle names a key twice")
        return dict(pairs)

    def not_json(token: str) -> object:
        raise VarsError(f"{token} is not JSON")
    text = raw.decode("utf-8")
    if nesting(text) > MAX_NESTING:
        raise VarsError(f"the bundle nests deeper than {MAX_NESTING}")
    return json.loads(text, object_pairs_hook=one_reading, parse_int=_whole, parse_constant=not_json)


def main(argv: List[str]) -> int:
    """The command line: exit 0, 1 or, for a fork that names no one, 4 is a verdict, 2 a refusal of the bundle or the
    command line, 3 an error of this file, which no verdict uses (an uncaught Python error would exit 1, the code of a
    negative verdict)."""
    try:
        return _run(argv)
    except Exception as e:
        print(f"error: {type(e).__name__}: {e}", file=sys.stderr)
        return 3


def _run(argv: List[str]) -> int:
    if len(argv) == 2 and argv[0] == "judge-fraud":
        try:
            result = judge_portable(read_bundle(Path(argv[1]).read_bytes()))
        except (VarsError, ValueError, KeyError, TypeError, OSError) as e:
            print(f"refused: {e}", file=sys.stderr)
            return 2
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0 if result["refuted"] else 1
    if len(argv) == 3 and argv[0] in ("verify-equivocation", "verify-extends"):
        try:
            result = compare_projections(read_bundle(Path(argv[1]).read_bytes()), read_bundle(Path(argv[2]).read_bytes()))
        except (VarsError, ValueError, KeyError, TypeError, OSError) as e:
            print(f"refused: {e}", file=sys.stderr)
            return 2
        print(json.dumps(result, indent=2, sort_keys=True))
        if argv[0] == "verify-equivocation":
            return 0 if result["equivocation"] else 4 if result["relation"] == "forked" else 1
        return 0 if result["relation"] in ("same", "extends") else 1
    cmds = ("verify-projection", "verify-attestation", "verify-frame",
            "inspect-projection", "inspect-attestation", "inspect-frame")
    opts = list(zip(argv[2::2], argv[3::2]))
    if len(argv) < 2 or argv[0] not in cmds or len(argv) % 2 \
            or not all(k in ("--require", "--kernel") for k, _ in opts):
        print(USAGE, file=sys.stderr)
        return 2
    cmd = argv[0]
    pins = [v for k, v in opts if k == "--require"]
    modules = [v for k, v in opts if k == "--kernel"]
    if cmd.endswith("-frame") and modules:
        print(USAGE, file=sys.stderr)
        return 2
    if cmd.startswith("verify-") and not pins:
        print("refused: verify needs --require PUBKEY, keys you trust; inspect-* checks consistency only",
              file=sys.stderr)
        return 2
    try:
        bundle = read_bundle(Path(argv[1]).read_bytes())
        keys = [bytes.fromhex(k) for k in pins]
        kernels = [Path(m).read_bytes() for m in modules]
        if cmd.endswith("-projection"):
            result = verify_projection(bundle, require=keys, kernels=kernels)
        elif cmd.endswith("-frame"):
            result = verify_frame_attestation(bundle, require=keys)
        else:
            result = verify_attestation(bundle, require=keys, kernels=kernels)
    except (VarsError, ValueError, KeyError, TypeError, OSError) as e:
        print(f"refused: {e}", file=sys.stderr)
        return 2
    if cmd in ("inspect-attestation", "inspect-frame"):  # the bundle's own policy is no trust anchor, so its acceptance has its own word
        result["accepted_under_own_policy"] = result.pop("accepted")
    elif cmd == "verify-frame" and not result["root_signed"]:
        result.pop("accepted")
    print(json.dumps(result, indent=2, sort_keys=True))
    if cmd == "inspect-projection":
        ok = result["witnessed"] and result["data_ok"] in (True, None) and result["rules_status"] == "known"
    elif cmd == "verify-projection":
        ok = (result["witnessed"] and result["data_ok"] is True and result["rules_status"] == "known"
              and not result["required_missing"])
    elif cmd in ("inspect-attestation", "inspect-frame"):
        ok = result["accepted_under_own_policy"]
    else:
        ok = result.get("accepted", False)
    if modules:  # the reader asked for the output to be checked here: the witnesses' word is not enough
        ok = ok and result["kernel"] == "verified_here"
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
