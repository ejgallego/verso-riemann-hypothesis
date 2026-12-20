# Generalized Riemann Hypothesis — Verso Blueprint

This [Verso Blueprint](https://github.com/leanprover/verso-blueprint) presents
116 declarations from the community Lean 4 proof of the Generalized Riemann Hypothesis for
Dirichlet $L$-functions. The landing page follows the argument from zeros on the critical line
back through a prime bound to a comparison of covolumes and indices. The 13 chapters develop
the three estimates behind that comparison and the lattice and analytic foundations.
Inline references open the corresponding statements.

- **Official mirror**: <https://x80.org/rh-bp/>
- **GitHub Pages mirror**: <https://ejgallego.github.io/rh-bp/> ([`ejgallego/rh-bp`](https://github.com/ejgallego/rh-bp))
- **Upstream formalization**: [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/9b603cc61730eda8ae8ffdc9e7360f7f80b59931) at `9b603cc6173` (carried as the [`riemann-hypothesis`](riemann-hypothesis/) submodule)

The Blueprint captures 114 Lean docstrings. Of these, 113 supply the headline statement.
The [public half-plane theorem](GRHBlueprint/Chapters/CriticalLine.lean) leads with its
reviewed Verso statement and keeps the docstring for comparison. Two declarations without
a docstring, `DirichletLNonvanishingRightOfHalf` and `New.Data.targetDim_pos`, also use Verso
statements. Proof blocks explain the formal argument. Each source link goes to the owning
repository at its pinned revision, including TauCeti’s definition of height.

The 26 Readers cover all 13 chapters, from the five public conclusions to Theorems A–C,
the prime remainder’s poles and the determinant bound on colength. On the public half-plane
card the Reader appears as **Prose statement**. The Lean mark offers **Docstring** as
an extra layer. On the other 25 cards, open the Lean mark and choose **Show** or
**Side by side** in the Reader row. Use **Back to Lean** to return.
The ↔ link under the statement opens a review with a comparison of the Reader,
the Lean signature and the adopted docstring. The comparison records what the reviewer checked.
Each review binds all three inputs. Twenty-five reviews target theorem or lemma statements,
including the definitions of named propositions.
The upper-chain datum review targets the structure definition and its fields. [File-backed Reader texts](GRHBlueprint/Reader/) · [Claims and reviews](GRHBlueprint/Realizations.lean)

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
python3 scripts/audit_glyphs.py

# Check the catalog against the compiled declarations and exercise the rendered-site audit
./scripts/ro.sh lake env lean scripts/check_spine_terms.lean
# Check the prime-sum and colength declarations and witnesses for Wave 5
./scripts/ro.sh lake env lean scripts/check_wave5_witnesses.lean
python3 scripts/audit_spine_negative.py
```

Figure labels use an embedded face, "GRH Figure Sans", built from subsets of Liberation Sans,
DejaVu Sans and Noto Sans Math (`GRHBlueprint/Diagrams/fonts/`, with licences). Its advances are
baked into `GRHBlueprint/Diagrams/FigureFont.lean`, where `FigureFont.width` measures a
single-style run in SVG user units. When measuring a label, collapse repeated spaces as the SVG renderer
does for ordinary text. Formula runs preserve those spaces.
The same run writes the glyphs' vertical ink bounds, measured on the shipped subsets, to
`GRHBlueprint/Diagrams/GlyphBounds.lean`. `GRHBlueprint/Diagrams/MathBox.lean` uses both tables
to lay out labels that need stacked fractions, evaluation bars, stretched delimiters or matrices. Each run
is still SVG text in the face. The label's linear reading is in `data-label`, and the audits
rebuild that reading from the painted parts and check their geometry. A compound numerator or
denominator reads in brackets, as in `(V + 2δ)/d_T`.
`GRHBlueprint/Diagrams/Compose.lean` gives labels and formulas their measured envelopes, so a
figure can be stacked with Illuminate's composition instead of hand-placed coordinates.
Every schematic figure (`critical-strip`, `cancellation`, `seesaw`, `exchange`, `spine`, `places`,
`spanning`, `twists`, `long-forms`, `remainder-terms` and `colength-family`) is built this way, and
connectors between their boxes join named anchors. The audit also checks that each `spine` arrow stops just short of the box it
supports and that no connector ends loose, that each `seesaw` arrow joins the right pair of nodes
in its chain's colour, that the `critical-strip` partner 1 − s is the half-turn of s about 1/2,
and that the `places` boxes nest as the classes do and each holds its own weight.
`scripts/audit_wave5.py` reads the three signed windows of `remainder-terms` from the Lean
statement of the per-integer expansion and rebuilds the coefficient table by formal addition. It
checks that only the two `c_q` terms cancel and compares both column sums with
`card_aPlaces_mul_mainPrimeSum` and `totalRemainder_eq`. It also parses the `colength-family`
matrices in row order, multiplies them in both orders over the integers, recomputes the
determinants and tests row membership by residues mod 2 and 4. The product order comes from
`ColengthDvd.trans`. A matrix is a `MathBox.matrix`: rows of cells between stretched brackets,
which the audits read row by row and check as a grid.
`scripts/audit_glyphs.py` rejects figure text the face cannot draw. To add characters
or change sources, run `python3 scripts/build_figure_font.py --scan _out/site/html-multi`
(needs `fonttools[woff]` and the Debian font packages named in `fonts/README.txt`) and rebuild.

`scripts/ro.sh` mounts `./riemann-hypothesis` read-only via `bwrap` so Lake never modifies
the cached upstream build tree, and sets `LEAN_SRC_PATH` so external GitHub source links
resolve cleanly. Do not run `lake update` at the root.

## Publish

```bash
./scripts/publish.sh
```

Syncs `_out/site/html-multi/` to `ssh://x80.org/srv/www/rh-bp/` and pushes a GPG-signed
update to `ejgallego/rh-bp` (`main`).
