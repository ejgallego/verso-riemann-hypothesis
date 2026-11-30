# Generalized Riemann Hypothesis — Verso Blueprint

Standalone [Verso Blueprint](https://github.com/leanprover/verso-blueprint) covering the
top-level 29-node proof spine of the community-maintained Lean 4 formalization of the
Generalized Riemann Hypothesis for Dirichlet $L$-functions.

- **Official mirror**: <https://x80.org/rh-bp/>
- **GitHub Pages mirror**: <https://ejgallego.github.io/rh-bp/> ([`ejgallego/rh-bp`](https://github.com/ejgallego/rh-bp))
- **Upstream formalization**: [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis) (carried as the [`riemann-hypothesis`](riemann-hypothesis/) submodule)

Statements are adopted directly from each Lean declaration's own docstring via
`leanDocstring` (except `DirichletLNonvanishingRightOfHalf`, which carries a Verso
statement), while proofs paraphrase the Lean proof structure and link every declaration
to the pinned upstream commit.

## Setup & Build

```bash
git clone --recurse-submodules https://github.com/ejgallego/verso-riemann-hypothesis.git
cd verso-riemann-hypothesis

# Restore prebuilt Mathlib, Tau Ceti, and GRH caches (no local Mathlib rebuild needed)
(cd riemann-hypothesis && lake exe cache get)

# Build the Blueprint library, generate the HTML site, and verify it
./scripts/ro.sh lake build
./scripts/ro.sh lake exe vbp build
./scripts/ro.sh lake exe vbp check
python3 scripts/audit_spine.py
```

`scripts/ro.sh` mounts `./riemann-hypothesis` read-only via `bwrap` so Lake never modifies
the cached upstream build tree, and sets `LEAN_SRC_PATH` so external GitHub source links
resolve cleanly. Do not run `lake update` at the root.

## Publish

```bash
./scripts/publish.sh
```

Syncs `_out/site/html-multi/` to `ssh://x80.org/srv/www/rh-bp/` and pushes a GPG-signed
update to `ejgallego/rh-bp` (`main`).
