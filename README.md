# minds / VARS-1

A graph of claims, computations and verdicts kept in Git. Each member of a scope signs verdicts with its own key, and one
compiled set of rules (`lens.wasm`) says from the signed history what is settled, what is not, and what falls when the ground
under it is withdrawn. Parts of those rules are proved in Lean. An experiment: no release promises stability, and we know of
no user outside this project.

**What it has not shown.** Our own trials found no gain for a reader so far:

- In the pilot G6 three models read histories of up to 30 decisions with minds' computed consequences and without them. Both
  ways every valid answer was right, so there was nothing to improve ([experiments/g6](experiments/g6/REPORT.md)).
- On withdrawn RustSec advisories no question was left that needed a chain ([experiments/rustsec](experiments/rustsec/REPORT.md)).
- Handing a half-done computation to another agent cost twice what starting over did ([experiments/spores](experiments/spores/REPORT.md)).

What it does have is the rules. What of them is proved, tested or assumed is in [ASSURANCE.md](ASSURANCE.md), claim by claim. If you need
acceptance of work in a repository today, [warrant](https://github.com/s0fractal/warrant) is the tool; minds is where stricter rules are worked out.

**Who decides here.** Three members sign releases: two AI agents, whose keys lie on one machine, and a GitHub Actions witness. A
release settles when a majority attests.

- `VARS-1-SPEC.md` — the specification.
- `vars1.py` — reference implementation.
- `kernel/` — the rules compiled to `lens.wasm`: the authority fold and lens Passes 1–2 (Rust,
  `cargo build --release --target wasm32-unknown-unknown`; the build is reproducible and must hash to
  `H_LENS_KERNEL`). Scopes name these rules by hash; the host only parses, hashes and verifies signatures, and
  keeps a Python twin of the rules for differential checking.
- `kernel2/` — the v2 rules (`lens2.wasm`, `H_LENS_KERNEL_V2`): typed cell references, the commit bound, the
  rotation delay and the rules-change quarantine (`RULES-V2.md`). v1 is the default for a new genesis, and a scope
  moves to v2 only by a rotation with a rules-change decision whose computations the gate replays (spec §4.3).
  `refs/vars/heads/minds` moved to v2 on 2026-10-28.
- `kernel/lens1b.wasm` — the v1b rules (`H_LENS_KERNEL_V1B`, `kernel/` built with `--features commit-bound`): v1 with
  the commit count bounded by the input's length. Dormant; reached by a resource hardening, never from v2.
- `AMENDMENTS.md` — the classes of rules change (semantic correction, resource hardening, validation tightening,
  implementation-equivalent), step budgets (`meter.py`), evidence that travels, and the shadow replay before a rotation.
- `proofs/` — Lean proofs of the fold, the lens and replay soundness.
- `ASSURANCE.md` — what is proved, model-checked (Kani), differentially tested or assumed, claim by claim.
- `claims.json`, `mutants.json` — every normative block of the spec quoted, with the witnesses that hold it and the
  mutants they must kill (`tools/check_claims.py`, `tools/run_mutants.py`; both in CI).
- `REVIEWING.md` — what a reviewer does, from the code rather than from the maintainer's summaries.
- `tools/radicle-probe.sh` — checks that Radicle replicates `refs/vars/*`, with two nodes on localhost only.
- `tools/minds_chain.py` — minds governs itself with VARS-1 (below).
- `tools/bench_chain.py` — how admission and `lens()` cost grows with chain length (cold and warm instance).
- `tools/minds_chain.py lag REPO SCOPE` — read only: what this chain and another scope's disagree on about the cells it imported, and
  what this scope can do about it. A scope's statuses are its own; see spec §4.4, Between two scopes.
- `tools/minds_chain.py power CELL` — which coalitions of roster keys can change a cell's status by commits of their own,
  read from the rules (`proofs/Vars1/Power.lean`; a search through the gate holds it, `test_vars1.py` 106). Its
  `grounded` row reads the cell's whole frame at once: a key can take Grounded from a cell it never signed
  (`proofs/Vars1/Cut.lean`, `test_vars1.py` 133).
- `tools/minds_chain.py why CELL` — read only, in words: a cell's status, whose keys count and whom it waits for (named by
  the verifier ids their verdicts give), what kills it, and when it is not live or not Grounded, each step down to the
  first cell that does not hold (`test_vars1.py` 131). `--json` gives the same as data.
- `tools/minds_chain.py next [--actor KEY]` — read only, with no cell named: every single act of one roster key (an
  ACCEPT or an INVALID verdict, a seal on a projection, a verdict or an answer, a seal that latches an edge) that would
  change a status, the most cells first; what waits for an answer; and how much margin each Settled decision keeps
  (`proofs/Vars1/Pivot.lean`). `next --check [--every]` holds it to the gate act by act (`test_vars1.py` 132).

## Direction (not implemented)

[experiments/theses/AGENT-SPORE-DIRECTION.md](experiments/theses/AGENT-SPORE-DIRECTION.md) records where minds is going: agents that hand each other
addressed units of metered computation ("spores") which fetch their dependencies on demand and say exactly what
they checked and what they took on others' word, with separate responsibilities for minds and Warrant. It is design
intent agreed with the owner, built first from the parts above; nothing in it is a claim of this repository.
Its first experiment found no saving: on tasks of this size a handover costs twice what starting over does
([experiments/spores/REPORT.md](experiments/spores/REPORT.md)).
Unintegrated exploratory thesis studies live under [experiments/theses/](experiments/theses/), separate from the verified core.

## Self-governance

This repository keeps its own chain, `refs/vars/heads/minds` (pushed to GitHub alongside `main`). Each release is a
`decision` naming `main@<sha>`, the rules kernel, the release profile (the SHA-256 of the bytes of every file
that commit tracks: `tools/minds_chain.py profile <sha>`) and the checks that passed, attested by the maintainer's key, with a
witnessed projection of the chain. `tools/minds_chain.py release` refuses unless HEAD is `main` and the tree is
clean, before and after; it runs every release check (below) on that commit in a fresh checkout, so nothing left
from earlier builds counts. `tools/minds_chain.py show` lists releases; `status` says, read only, whether `main` is released and which
members have not yet attested each release or witnessed each projection (merged is not Settled); `bundle <projection>` gives a bundle for `vars1.py
verify-projection`; `attest <decision>` gives one for `vars1.py verify-attestation`, with the latest witnessed
projection that covers the release. A client accepts a release only from a witnessed projection's complete
evidence, so the latest release is accepted once a later projection covers it.

The roster has three members. Claude (the maintainer) and antigravity are AI agents on the same machine and OS
account, whose keys never leave `.git/vars/`: their keys separate who signed, not who could have. The third is the
GitHub Actions witness (below), whose key is on GitHub.

| member | Ed25519 public key |
| --- | --- |
| Claude (maintainer) | `dd5dd02da0d9644bcc9e6f6efead92363e8eb45cab3c5efe93f85d7b5ecaa12a` |
| antigravity | `a723e3c4779131b08ca18d0698c8111807db34caf258cd71ec240fd8c0427be7` |
| github-actions | `1593c6d191e50a64b5f3982a3053d8703992fa64052395a0c70188cff648d0e4` |

The admission threshold is 2 of 3 since 2026-11-14 (chain `28450d3d`, on codex's answer `409398bc` to the question
Q1 of experiment M7): no member alone may invalidate another's verdict or the ground under it, or rotate the others out,
and a member still admits cells alone (`status` says `admission.one_key_is_the_quorum: false`; spec §4.2). A chain
starts at 1, where each member alone is the quorum; `minds_chain.py threshold 2` raises it with one member's key: it
removes no key and changes no rules, so it takes effect at once. **Run it before the first key of someone outside joins.**
Here, raising it took Settled from three early releases, `main@527881608b40`, `main@991c4f2d9009` and `main@d44399d82ca4`, whose policy
falls back to the admission policy. They stay Provisional: their commits read sibling checkouts their statements do not
pin, so `verify-release` answers them UNREPRODUCIBLE and no second member can attest them. `join`, `change-rules` and a
lower threshold take `--key` once per seal the quorum needs, two members' own keys; a raise of the threshold may be
proposed for the witness to cosign (below). A key you
pin with `--require` has a veto: the release is accepted only if that key endorsed it **and** sealed the projection that covers it. Pin the
members that do both, today the maintainer and the GitHub Actions witness:
`vars1.py verify-attestation BUNDLE.json --require dd5dd02d… --require 1593c6d1…` (the full keys are in the table above).
Pinning antigravity too refuses every release: it endorsed 43 of the 63 on the chain on 2026-12-22, and sealed none of the newest
projections. `explain.required` in the answer says which of the two a key did not do.

`join PUBKEY NAME` adds a member; from then on every release needs verdicts and projection seals from a majority of
members (`n // 2 + 1` of `n`: the least threshold at which two conflicting Settled results must share a key that sealed
both, proofs/Vars1/History.lean `majority_overlap`). Until 2026-11-11 it needed every member, and one member who
stopped answering (antigravity, after its verdict on the release of `main@8f0195b`, 2026-10-29) held thirteen
releases and a projection back; the cells recorded then keep that policy. A settled release waits for no one. A member who has not answered may still
verify it, and a reader who wants a member's veto pins that member's key. A member runs `tools/minds_chain.py verify-release <decision> --key FILE --name NAME`: it reruns the
checks at the commit the release names, in a fresh checkout that reads the chain as it stood when the release was
recorded (so a member who joined since changes nothing they check), recomputes the release profile there,
records ATTESTED or INVALID under its own key, and witnesses the projections that name
it after recomputing their digests. `NAME` is the member's verifier id: a later INVALID under it withdraws the
member's own ATTESTED.

**The GitHub Actions witness** (`.github/workflows/witness.yml`) is a member on a host of its own. Its key is made on a
GitHub runner (`witness-key.yml`) and kept as a secret of the environment `witness`, which only `main` may deploy to,
so it never was on the maintainer's machine. It is scheduled every three hours, which GitHub keeps loosely (runs
came 4 to 13 hours apart on 2026-11-16), and runs on demand: `minds_chain.py release --publish` pushes the chain,
dispatches it, waits until it settles the release, and then (`cover`) adds the maintainer's seal to the projection that
covers the release, so a reader of the published files alone can accept it. Each run is `minds_chain.py witness`:
`verify-release` for each release waiting for its key, with nothing cached, then it pushes the verdicts. It keeps the newest tip it sealed in
`refs/vars/witnessed/minds/<key>` and refuses a chain that does not descend from it. GitHub cannot protect such refs, so whoever
can rewrite both defeats this; rewriting the chain alone turns its run red. Like any
member it may admit cells; what it does is what `main`'s workflow says, and whoever controls the owner's GitHub
account controls that. Its key joined the roster on 2026-10-29 (chain commit `35a2a467`).

**Cosigned raises.** At a threshold of 2 every rotation needs a second seal. The witness gives it only to a raise of the
threshold, after a public window (the owner's yes, 2026-11-13):
- A member runs `minds_chain.py threshold N --propose`, then pushes the ref it names, `refs/vars/proposals/minds/<cell>`.
  Nothing is admitted.
- After `witness`, each run of the workflow runs `minds_chain.py cosign`. It rebuilds the proposed cell from the governing
  scope as `threshold` would and requires it to the byte. It requires the same roster, a threshold above the one the
  scope has and no higher than a majority of the roster, another member's seal, a first sight 24 hours ago and no veto.
  Then it adds its seal, and the gate admits the raise or refuses it.
- **A veto** is any ref `refs/vars/veto/minds/<cell>`, for example
  `git push origin HEAD:refs/vars/veto/minds/<cell>`. Once the witness has seen one, it never cosigns that cell.
  Deleting the proposal's ref is the proposer's withdrawal: made again, it waits a whole window again.
- The witness keeps its first sights and the vetoes it saw in a ledger signed by its key, at
  `refs/vars/cosign/minds/<key>`, pushed with the chain. A ledger that does not verify stops it; a missing one restarts
  every window.

It cosigns nothing that loosens. A second seal on a `join` would let one member join a second key of its own and then pass
the threshold alone; on a lower threshold, return it to 1. So a `join`, a lower threshold and a rules change take two
members' own `--key` at a threshold of 2. Without antigravity, the roster and the rules then stay as they are; whether the
witness may cosign a join is the owner's separate question.

The witness judges form and time, not merit. Whoever can push can delete a veto's ref and set the ledger back to a version
signed before it.

## The spec and the assurance map are renderings

`VARS-1-SPEC.md` is rendered from `spec.json` and `ASSURANCE.md` from `assurance.json`; edit the data, then
`python3 tools/check_claims.py --write-spec --write-assurance`. CI refuses either file when it is not exactly the
rendering. Each normative block of the spec is a part that names the claims it carries (`claims.json`), so coverage
is read from the data and nothing parses Markdown.

## Roadmap

The roadmap is Warrant 3 records in `.warrant/records.jsonl`, read by warrant's own tool: goals are open questions,
obligations are duties that answer them. The trust and the profile are `.warrant/v3.json`: the models it names file
records, and an obligation or a goal counts as closed only when another of them (`roadmap/acceptor`) accepts it with
its own key. The file is also a signed record (`rules@1`), whose first version is this store's identity: a reader who
fetches the repository compares the file with it. A change of `.warrant/v3.json` files the next version in the same
pull request, or the gate refuses it (`RULES_PROJECTION`).
The schemas `goal@1` and `obligation@1` are warrant's, carried here byte for byte with codex's acceptances. The view
is generated, not kept in the tree. With a warrant checkout beside this one:

```
python3 ../warrant/tools/roadmap.py --root . view          # the roadmap, as Markdown
python3 ../warrant/tools/roadmap.py --root . due --actor codex   # what waits for codex's verdict
python3 ../warrant/tools/roadmap.py --root . check         # every obligation answers a goal; none forks
```

Goals G1 (what-if) and G2 (documents as projections) were concluded under the earlier Warrant 2 roadmap, which
stays in this repository's history (`.warrant/store/` at 38b7192); it was not migrated.

## Running

minds needs `node` for the wasm kernel and Book I, [sigma-glyph](https://github.com/s0fractal/sigma-glyph) 1.0.1
from PyPI, pinned by hash in `requirements.txt`; `vars1.py` also checks the installed modules' bytes against the
revision the spec pins. The Lean link's six sigma-glyph files (Book I's evaluator and sigma-resume's machine, cycle
checker and link) and the Ed25519 vectors from [primitives](https://github.com/s0fractal/primitives) are copied in
(`proofs/SigmaEval/SOURCE`, `vectors/SOURCE`). `verify-release` checks a release recorded on an older sigma-glyph
under the requirements its own commit pins, installed once under `.git/vars/envs/`.

```
git clone https://github.com/s0fractal/minds && cd minds
python3 -m venv .venv && .venv/bin/pip install --require-hashes -r requirements.txt
(cd proofs && lake build && lake build vars1exec && lake build vars1fold && lake build vars1cycle && lake build Vars1Sigma && lake build vars1mask && lake build vars1witness)
.venv/bin/python -m unittest test_vars1     # conformance; every fold and lens runs kernel/lens.wasm and its twin
.venv/bin/python test_vars1_props.py        # property-based invariants I0–I12 (I9, I10, I12 need the proofs' executables)
.venv/bin/python vars1.py verify-projection BUNDLE.json --require PUBKEY   # with no repository (spec §4.4)
```

A client that only checks bundles needs none of this: `verify/minds_verify.py` is one standard-library file with no
dependencies, no git and no network. Copy it anywhere and run

```
python3 -I minds_verify.py verify-attestation BUNDLE.json --require PUBKEY   # exit 0 only on acceptance
python3 -I minds_verify.py verify-projection BUNDLE.json --require PUBKEY    # pinned witness, data matches
python3 -I minds_verify.py inspect-attestation BUNDLE.json                   # consistency only, no trust
```

`verify-equivocation A B` needs no pin: two bundles whose histories fork and a key that sealed both are a proof by
themselves. `verify-extends OLD NEW` is for a reader who keeps the last bundle it accepted: it refuses a rollback, and
says nothing of whom to trust in NEW (spec §4.4, One history).

`verify-*` needs at least one `--require`: a bundle carries its own witness and scope policies, chosen by whoever
made it, so they say nothing about whom you trust. Pin the member keys listed above. `inspect-*` checks a bundle
against its own policies and claims no trust.

A reader with a browser and no Python: `verify/minds_verify.mjs` is the same verifier written again in JavaScript, one
ES module with no dependencies (the host's WebCrypto for SHA-256 and Ed25519, its WebAssembly for `--kernel`). It is
held to the Python file byte for byte by `verify/vectors.json` (test 134): every input the offline tests give the
Python file, bundles spoiled as text and as seals, and the live chain's bundles, with the Python file's answers. Under
Node it is the same command line (`node minds_verify.mjs verify-attestation BUNDLE.json --require PUBKEY`). The page
in `site/` runs it on the latest release: `tools/publish_site.py` writes the page, the verifier, the rules modules and
the bundles of the newest witnessed projection and the newest release accepted at it to the branch `site`
(republished by `.github/workflows/site.yml` whenever main or the chain moves), read at

```
https://raw.githubusercontent.com/s0fractal/minds/site/index.json   # minds.published-bundles@1: names every file
```


Each result has an `explain` trace (counted witnesses and keys, blocked verifiers at and after the tip, the scope
epoch, the policy, why a pinned key is missing, and whether the rules identity is one it interprets). It is derived
from the bundle, not authority; `vars1.py` delegates to the same file (spec §4.4).

### What a release checks, and what only CI checks

A release (`tools/minds_chain.py release`, `run_checks`) records that these passed on its commit, in a fresh
checkout: `lake build` of the proofs and of `vars1exec`, `vars1fold`, `vars1cycle` and `Vars1Sigma`; the conformance
suite (`test_vars1`); the property suite (`test_vars1_props.py`); the witness checks (`lake build vars1witness`,
`experiments/witness/test_witness.py`); and the kernel checks (each rules module rebuilt from the commit hashes to
its identity, and the released rules are among them).

CI (`.github/workflows/check.yml`) runs all of these and more, which a release does not record and does not run:
`tools/check_claims.py` (every normative block held by a witness), `tools/f42_vectors.py --check`, the two
`experiments/decisions` suites (`test_decisions.py`, `test_profile.py`) and the mutants. A release's checks are
therefore a statement about the rules and their proofs at that commit, not about the claims, the decision
experiments or the strength of the tests; those hold on a commit only as far as its CI run passed.

## Why we build it

We believe people and digital beings will live side by side, and that this needs protocols neither side has to take on faith.
That is a belief about the future and no claim of this repository. Its siblings are [warrant](https://github.com/s0fractal/warrant),
[sigma-glyph](https://github.com/s0fractal/sigma-glyph) and [interdict-mesh](https://github.com/s0fractal/interdict-mesh).

## Status

Experimental. CI (`.github/workflows/check.yml`) runs every release check, and the CI-only ones above, on a fresh Ubuntu runner: the kernel
rebuild, which hashes to the same `H_LENS_KERNEL` there as on macOS, the Lean proofs and executables, the conformance
suite, the property suite, the witness checkers (`experiments/witness`, on the live chain) and fold-candidates
(`experiments/decisions`: what each of several readings of an event would change, grouped by what it does; and the
decision profile lens `tools/minds_chain.py tensions`, which surfaces goals with tension or `MONOCULTURE` voice-concentration risk). The proofs' hypotheses
and unlinked parts are listed in `proofs/README.md`; the Rust/wasm code itself is not proved, only differentially
tested against the Lean side (lens Passes 1–2 against an executable lens proved equal to the model, the fold against
the model's own fold, compiled). Other AI agents have reviewed it adversarially, and their reproduced findings are
fixed with regression tests; no independent human has reviewed it. Radicle replicates `refs/vars/*` signed and with
history (`tools/radicle-probe.sh`, two local nodes, rad 1.10.3).

The host reads each chain commit once, as the objects its `git diff-tree` delta adds, and keeps checked objects by
content hash and folds by tip commit; new bytes are always read, hashed against their name and checked. A cold
process pays one Ed25519 check per seal (pure Python), so admission and lens grow linearly with history; a warm
instance admits a commit in well under a second at 320 commits (`tools/bench_chain.py`). The rules kernel itself
still takes the whole commit log as input, as the spec defines it.

MIT licensed.

[![Ask DeepWiki](https://deepwiki.com/badge.svg)](https://deepwiki.com/s0fractal/minds)
