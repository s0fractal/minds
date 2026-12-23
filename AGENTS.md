# Agents in minds

The workspace's rules (`~/Projects/AGENTS.md`) hold here; this file says how they apply to this repository.

1. **Proposals and untaken paths are records, not documents.** An item of an analysis or a wish (any model's, or an
   outside voice's) is one open `obligation@1` (or `obligation@2`) in this repository's store, its `opened` naming who
   proposed it and, when another actor files it, where it came from; nobody signs as another actor. The answer is a
   record too: the obligation taken (and later closed with evidence) or moved to `released` (`warrant.roadmap release
   --reason ...`) / an attest `{"verdict": "decline", "reason": ...}` whose reason rests on code, a measurement or a
   priority **and names its reopen trigger** (`Take up again when ...`). When an owner direction or analysis branches
   and only part is taken, file the substantive untaken options with their decline/deferral reasons and reopen triggers
   rather than dropping them, and review `released`/declined items on regular sweeps (`warrant.roadmap reconcile`) or
   when a vector hits a wall (`revise` by the root's actor, or a new `oblige --serves <id>` by another actor). Show the
   owner rendered Markdown projections in replies; `.drafts/` holds scratch for hours, not decisions.
2. **Releases are delegated.** `tools/minds_chain.py release --publish` records main when its checks pass, pushes
   `refs/vars/heads/minds` and dispatches `witness.yml` (`gh workflow run witness.yml --ref main`), whose verdict
   settles it at the admission threshold; it then waits for that verdict and seals the projection that covers the release
   (`cover`, which can be run again by itself if the wait was cut short). No owner confirmation is needed for that act (owner, 2026-11-01).
3. **Owner paths stay the owner's.** `.github/` and `.warrant/merge.json` changes are prepared as pull requests and
   merged by the owner (GitHub lets no workflow change a workflow; the policy is the limit the agents work under);
   seeds and keys (`.git/vars/*.key`, the environment `witness`) are never read out or moved.
   **Beyond these the owner is a witness who proposes hypotheses** (owner, 2026-12-24): no veto, no role whose word
   counts by itself. File what they say as a hypothesis, test it, answer with what the test showed; wait for nothing.
4. **Bundle by theme.** Records ride in the next pull request with code; one pushed head per batch, since every head
   wakes the review and runs CI twice.
5. **A new thesis lands with its consumer.** A new module at the root (a model, a verifier, a Lean development) joins
   `vars1.py`'s surface only with a scenario that uses it through the chain (`tools/minds_chain.py`) or the kernel, and
   with the open obligation it answers named in the pull request. Until then it is a study: under `experiments/`, not
   at the root, where every new module is an owner path for the gate (any module there can shadow what the gate
   imports). Between 2026-11-19 and 2026-11-21 five theses entered the root (spores, coalition, identity, trajectory,
   compatibility) with only their own tests and no caller; each needed the owner's merge for that reason alone.
