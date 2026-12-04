# Generalized Riemann Hypothesis — Verso Blueprint

This [Verso Blueprint](https://github.com/leanprover/verso-blueprint) presents
116 declarations from the community Lean 4 proof of the Generalized Riemann Hypothesis for
Dirichlet $L$-functions. The landing page follows the argument from zeros on the critical line
back through a prime bound to a comparison of covolumes and indices. The 13 chapters develop
the three estimates behind that comparison and the lattice and analytic foundations.
Inline references open the corresponding statements.

- **Official mirror**: <https://x80.org/rh-bp/>
- **GitHub Pages mirror**: <https://ejgallego.github.io/rh-bp/> ([`ejgallego/rh-bp`](https://github.com/ejgallego/rh-bp))
- **Upstream formalization**: [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/1a70e066892efb3a6b8bf5a2dee2dfcd0283e8c6) at `1a70e066892` (carried as the [`riemann-hypothesis`](riemann-hypothesis/) submodule)

114 statements adopt their declaration’s own Lean docstring. The two declarations without a
docstring, `DirichletLNonvanishingRightOfHalf` and `New.Data.targetDim_pos`, have explicit Verso
statements. Proof blocks explain the formal argument. Each source link goes to the owning
repository at its pinned revision, including TauCeti’s definition of height.

All 13 chapters have a **Reader** view for at least one declaration. The 26 Readers cover the
five public conclusions and 21 results and definitions along their proof, from Theorems A–C
to the prime remainder’s poles and the determinant bound on colength. Choose **View as** on
a chapter page or open a card’s comparison to read the prose beside the compiled Lean
signature and the adopted docstring. The comparison records what the reviewer checked.
Each review binds all three inputs. Twenty-five reviews target theorem or lemma statements,
including the definitions of named propositions.
The upper-chain datum review targets the structure definition and its fields. [Reader texts](GRHBlueprint/Reader/) · [Claims and reviews](GRHBlueprint/Realizations.lean)

The [spine catalog](scripts/wave1_spine.json) records statement and proof dependencies separately.
For definitions, statement dependencies include the defining expression or structure fields.
A proof dependency is additional to the statement. The catalog names each intervening Lean
declaration when a displayed edge abbreviates several proof steps.

The [VBP UX friction log](VBP_UX_FRICTION.md) records what readers see in theorem previews
and the grouped graph, with concrete proposals for navigating this proof.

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

# Check the catalog against the compiled declarations and exercise the rendered-site audit
./scripts/ro.sh lake env lean scripts/check_spine_terms.lean
python3 scripts/audit_spine_negative.py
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
