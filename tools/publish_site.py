#!/usr/bin/env python3
"""The release check site: the page, the JavaScript verifier, the rules modules and the live chain's bundles.

    .venv/bin/python tools/publish_site.py OUT      # write the site into OUT (a checkout of the `site` branch)

What it writes, at stable paths:
- `index.json` (`minds.published-bundles@1`): the chain's tip, the published projection and release, the roster with
  each key's name, the rules modules, the verifier, each file with its SHA-256;
- `bundles/projection-<id>.json`: the newest witnessed projection, with its input and output (`minds_chain.py bundle`);
- `bundles/attestation-<decision>.json`: the newest release whose attestation at that projection is accepted under
  the bundle's own policy (`minds_chain.py attest`, at that projection), checked here with minds_verify.py;
- `bundles/frame-<decision>.json`: the ~12 KB `vars-1.frame-attestation@1` packet (`minds.revindex@1` closed-world frame +
  data-free projection) for the same release beside the full bundle, checked offline with `minds_verify.py verify-frame`;
- `rules/<id>.wasm`: every rules module the verifier interprets, named by its SHA-256 (the page runs one with
  `--kernel`, and the verifier uses it only when its hash is the projection's rules);
- `index.html`, `page.mjs`, `since.mjs`, `style.css` (site/), and `minds_verify.mjs` (verify/), as of this checkout's commit.

Older bundle files in OUT stay: a reader who kept a link keeps the bytes. The same chain and checkout write the same
bytes (`published` is the chain tip's commit time), so `.github/workflows/site.yml` republishes on every change of
main or of the chain and commits only a difference. The index is the publisher's word, not a
trust anchor: the page asks the reader to pin keys, and the verifier counts only those. Nothing here signs or pushes.
"""
from __future__ import annotations

import datetime
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "verify"), str(ROOT / "experiments" / "witness")]
import vars1 as V  # noqa: E402
import minds_chain as MC  # noqa: E402
import minds_verify as MV  # noqa: E402
import frame as F  # noqa: E402
import revindex as RX  # noqa: E402

SCOPE = MC.SCOPE
RULES_FILES = {V.H_LENS_KERNEL: ROOT / "kernel" / "lens.wasm", V.H_LENS_KERNEL_V1B: ROOT / "kernel" / "lens1b.wasm",
               V.H_LENS_KERNEL_V2: ROOT / "kernel2" / "lens2.wasm"}


def build_frame_attestation(repo: V.GitVarsRepo, scope: str, decision_id: bytes,
                            pid: Optional[bytes] = None, tip: Optional[str] = None,
                            root_seals: Optional[list] = None) -> dict:
    """Build a compact (~12 KB) `vars-1.frame-attestation@1` packet for `decision_id` at `tip` (or `pid`'s tip)."""
    if pid is not None and tip is None:
        _, root_cells, _ = repo.read_cas_tree(repo.ref_commit(scope))
        atoms_now, _, _ = repo.read_cas_tree(repo.ref_commit(scope))
        tip = V.parse_utf8(atoms_now[root_cells[pid].slots[0]])
    T = F.Tip(V, repo, scope, tip)
    fr = F.frame(T, decision_id)
    ix = RX.Index(T)
    part = RX.closed_part(T, ix, fr)
    part["format"] = MV.REVINDEX_FORMAT
    dc = T.cells[decision_id]
    existing_atoms = set(part["atoms"])
    wanted_seals = {V.Seal.decode(bytes.fromhex(s)).h_scope_ctx for s in part["seals"]}
    scopes, need = [], set()
    cur = T.governing
    pending = wanted_seals | {T.governing}
    while cur is not None:
        sc = T.cells[cur]
        scopes.append(sc)
        pol_h = sc.slots[0]
        need |= {sc.h_supersedes, pol_h, V.parse_pol1(T.atoms[pol_h])[1]}
        pending.discard(cur)
        nxt = T.hv(sc.h_supersedes) if pending else []
        cur = nxt[0] if nxt else None
    eval_pol = dc.slots[3] if dc.slots[3] != V.H_EMPTY else T.cells[T.governing].slots[0]
    need |= {dc.h_payload, eval_pol, V.parse_pol1(T.atoms[eval_pol])[1]}
    for jh in fr["judges"]:
        jc = T.cells[jh]
        need.add(jc.h_attests)
        if jc.h_schema == V.H_SCHEMA["verdict"]:
            need.add(jc.slots[2])
    extra_atoms = sorted({T.atoms[h].hex() for h in need if h != V.H_EMPTY and h in T.atoms} - existing_atoms)
    out = {
        "format": MV.FRAME_ATTESTATION_FORMAT,
        "decision": decision_id.hex(),
        "scope": scope,
        "tip": T.tip,
        "epoch": T.governing.hex(),
        "rules": T.rules.hex(),
        "revindex": part,
        "root_seals": list(root_seals or []),
        "scopes": [sc.encode().hex() for sc in scopes],
        "extra_atoms": extra_atoms,
    }
    if pid is not None:
        out["projection"] = V.export_projection(repo, scope, pid, with_data=False)
    return out


def build_portable_fraud(T: F.Tip, ix: RX.Index, fraud: dict) -> dict:
    """Wrap `revindex.portable(T, fraud)` into a `minds.revindex-fraud@1` offline check bundle."""
    return {
        "format": MV.FRAUD_PROOF_FORMAT,
        "tip": T.tip,
        "root": ix.root.hex(),
        "size": len(ix.keys),
        "fraud": RX.portable(T, fraud),
    }


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _write(out: Path, rel: str, data: bytes) -> dict:
    (out / rel).parent.mkdir(parents=True, exist_ok=True)
    (out / rel).write_bytes(data)
    return {"file": rel, "sha256": _sha(data)}


def publish(out: Path) -> dict:
    repo = V.GitVarsRepo(ROOT)
    chain = repo.commit_chain(repo.ref_commit(SCOPE))
    lens = repo.lens(SCOPE)
    cells, atoms = lens["cells"], lens["atoms"]
    projections = []
    for cid, c in cells.items():
        if c.h_schema == V.H_SCHEMA["projection"] and lens["settled"].get(cid):
            tip = V.parse_utf8(atoms[c.slots[0]])
            if tip in chain:
                projections.append((chain.index(tip), cid, tip))
    if not projections:
        raise SystemExit("no witnessed projection on the chain")
    _, pid, ptip = max(projections)
    proj = V.export_projection(repo, SCOPE, pid)
    ki = V.parse_kernel_input(bytes.fromhex(proj["input"]), V.verify_projection(proj)["explain"]["rules"]["encoding"])
    # newest first, by the commit each was born at: the input's cell order is not the order of birth
    decisions = sorted(((c["birth"], c["id"]) for c in ki["cells"] if c["schema"] == V.H_SCHEMA["decision"]
                        and V.parse_utf8(atoms[cells[c["id"]].h_slot_name]).startswith(f"{SCOPE}/release/")),
                       reverse=True)
    chosen = None
    for _, did in decisions:
        att = json.loads(json.dumps(V.export_attestation(repo, SCOPE, did, pid)))
        r = V.verify_attestation(att)
        if r["accepted"]:
            chosen = (did, att, r)
            break
    if chosen is None:
        raise SystemExit(f"no release is accepted under its own policy at projection {pid.hex()}")
    did, att, r = chosen
    frame_att = build_frame_attestation(repo, SCOPE, did, pid)
    frame_check = MV.verify_frame_attestation(frame_att)
    if not frame_check["accepted_unless_refuted"]:
        raise SystemExit(f"published frame attestation did not verify for {did.hex()}")
    frame_bytes = (json.dumps(frame_att, indent=1, sort_keys=True) + "\n").encode()
    tip_atoms, tip_cells, tip_seals = repo.read_cas_tree(chain[-1])
    names = MC.key_names(tip_cells, tip_atoms, tip_seals)
    roster = [{"name": names.get(k, "unnamed"), "key": k.hex()} for k in MC.roster(repo)]
    index = {
        "format": "minds.published-bundles@1",
        "about": "The latest release of s0fractal/minds and the projection that covers it, as published by "
                 "tools/publish_site.py. The names and the roster are the publisher's word: pin the keys you trust.",
        "chain": "refs/vars/heads/minds",
        "chain_tip": chain[-1],
        # the chain tip's commit time, not the clock's: the same chain and checkout publish the same bytes, so the
        # workflow that republishes on every change (.github/workflows/site.yml) commits only what changed
        "published": datetime.datetime.fromtimestamp(int(subprocess.run(
            ["git", "show", "-s", "--format=%ct", chain[-1]], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout.strip()), datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "projection": {"id": pid.hex(), "tip": ptip, "witnesses": V.verify_projection(proj)["witnesses"],
                       **_write(out, f"bundles/projection-{pid.hex()}.json", (json.dumps(proj, indent=1) + "\n").encode())},
        "attestation": {"decision": did.hex(), "statement": r["statement"], "endorsers": r["endorsers_at_tip"],
                        **_write(out, f"bundles/attestation-{did.hex()}.json", (json.dumps(att, indent=1) + "\n").encode())},
        "frame_attestation": {"decision": did.hex(), "revindex_root": frame_check["revindex_root"],
                              "revindex_size": frame_check["revindex_size"], "root_signed": frame_check["root_signed"],
                              "bytes": len(frame_bytes),
                              **_write(out, f"bundles/frame-{did.hex()}.json", frame_bytes)},
        "roster": roster,
        "rules": [{"id": h.hex(), **_write(out, f"rules/{h.hex()}.wasm", p.read_bytes())} for h, p in RULES_FILES.items()],
        "verifier": {"main": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                                            check=True).stdout.strip(),
                     **_write(out, "minds_verify.mjs", (ROOT / "verify" / "minds_verify.mjs").read_bytes())},
    }
    for h, entry in zip(RULES_FILES, index["rules"]):
        if entry["sha256"] != h.hex():
            raise SystemExit(f"{entry['file']} does not hash to its rules identity")
    for name in ("index.html", "page.mjs", "since.mjs", "style.css"):
        shutil.copy(ROOT / "site" / name, out / name)
    (out / ".nojekyll").write_bytes(b"")
    (out / "index.json").write_text(json.dumps(index, indent=1) + "\n")
    return index


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    idx = publish(out)
    print(json.dumps({k: idx[k] for k in ("chain_tip", "projection", "attestation", "frame_attestation")}, indent=1))
