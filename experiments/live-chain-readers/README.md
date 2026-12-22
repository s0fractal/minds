# The live chain, read by three verifiers (2026-12-22)

The vectors hold the verifiers to each other on made-up histories. This holds them to each other on the real one: every release of
`refs/vars/heads/minds` as an attestation bundle, and its projections, through `vars1.py`, `verify/minds_verify.py` and
`verify/minds_verify.mjs`.

Chain of 134 commits, 63 releases, 66 projections:

- The three gave one exit code for each release, pinned on each member in turn, and the two offline files the same bytes.
- 33 projections: each later one extends the one before; asked the other way round, all 32 pairs are refused as a rollback.
- Pinned on `github-actions`, 18 of the 63 releases are accepted: the ones it endorsed. Pinned on antigravity, none, though it endorsed 43:
  a pinned key must also seal the projection that covers the release, and it sealed none of the newest. README told readers to pin all
  three; it now says whom to pin and why.

`run.py 4` takes every fourth release and projection (46 s). On all of them the first run took two and a half minutes to make the bundles.
