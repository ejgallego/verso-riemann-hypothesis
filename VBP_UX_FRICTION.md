# VBP UX friction on the Riemann Hypothesis Blueprint

A reader can now start at the five public conclusions and follow 304 prose links through 13 chapters. The same 116 declarations still have 193 statement dependencies and 139 additional proof dependencies. This log records where reading the proof diverges from inspecting its Lean evidence. We tested the generated site in Chromium under the deployment prefix `/rh-bp/` with Lean `v4.37.0-rc1`, Verso Blueprint `7b227808` and the community proof `cebbd892`. [Book source](GRHBlueprint/Blueprint.lean) · [Declaration and edge catalog](scripts/wave1_spine.json)

## 2.A · A textbook statement beside the adopted docstring

114 statements use their declaration’s own Lean docstring. Two use explicit Verso prose. In a disposable copy of the real `upper_chain_datum` block, adding a sentence inside the block while keeping `leanDocstring` made elaboration fail with “An adopted docstring and an explicit Verso body compete for the default statement”. A paragraph before the block works on the chapter page. Following a reference from another chapter opens the adopted statement without that paragraph. [VBP elaborator](https://github.com/leanprover/verso-blueprint/blob/7b227808f481e9766884c701e6f9a0481dfe32f8/src/VersoBlueprint/Informal/Block.lean#L266-L274)

| Node | What a reader needs when following a link |
| --- | --- |
| `short_ramified_span` and `short_span` | The first promises spanning by integral ramified forms whose conjugate values have squared norms at most `B = exp D.errorUnit`. Naming the allowance $f a(\log b)^3$ makes it possible to recognize its next occurrence. Theorem A(a) then bounds lifted norms simultaneously over translates and complex automorphisms, with the larger fourth-power allowance. Its Chromium card contained 13 distinct `D.*` names and needed 412 pixels of content in a 354-pixel scroll area. [Error unit](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/New/Reduction/Data/AdmissibleData.lean#L272-L273) · [Theorem A](GRHBlueprint/Chapters/ShortAndEnough.lean) |
| `upper_chain_datum` | The finite coefficients in `New.Data.IsChainDatum` assemble translates of the vacuum into a jointly invariant tensor. The support and integrality conditions apply at finite places. The bound on the sum of absolute values over each conjugate applies when the twist has empty ramification set. Those two sentences would give a reader a way into the exact conditions in the 550-character preview. [Formal predicate](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/New/UpperBound/Objects/Columns.lean#L989-L1000) |
| `public_primitive_zeros` and `public_rh` | One docstring refers to `LFunction_eq_zero_re`. The other names Mathlib’s Riemann Hypothesis. At the point of use the reader needs the positive modulus, primitive character and **open** strip for the first, and the pole and negative-even exceptions for zeta in the second. The chapter already supplies those quantifiers. [Public conclusions](GRHBlueprint/Chapters/CriticalLine.lean) · [Formal statements](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/Statements.lean) |

**Acceptance example.** Open the primitive-character link from the landing page. Show the consumer’s quantified reading and the exact adopted statement, each with a visible author/source, in the chapter, hover and standalone preview. Preserve the formal declaration’s source binding and byte verification. A correction to the reading should invalidate reviews of that reading while retaining valid evidence for the unchanged native declaration.

## 2.D · Hyperlinked reading and a glossary

A prose `bpref` can take the reader from an estimate to a checked definition without adding a mathematical dependency. The landing-page link to `main_amount_nonneg` opens the nonnegativity statement and navigates to its exact anchor. Inside the adopted `prime_remainder` statement, however, the rendered body has 12 `<code>` spans and zero anchors. `lambdaKResidueClass`, `logDerivMean` and `eventually_abs_primeRemainder_exp_le_inv_pow` all have nodes in this book. The `admissible_data` docstring likewise names `New.eventually_exists_data` in plain code. [Prime remainder source](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/New/Reduction/Zeros/PrimeError.lean#L54-L77) · [Data chapter](GRHBlueprint/Chapters/AdmissibleData.lean)

| Glossary entry | What the popup should explain |
| --- | --- |
| $R_q(x)$ | The weighted sum of $\lambda(n)(1/n-1/x)$ for $1\le n\le x$, less $\log x/\varphi(q)+c_q$. The notation suppresses the prime $d$ used in the weight. Link to `prime_remainder` and distinguish it from `total_remainder`, the remainder of an admissible datum. |
| $a$-places and $b$-places | The $a$-places have class $1\bmod q_0$. The $b$-places form a sparse chosen subset of class $-1\bmod q_0$ and have weight $b=a/x$. The other places have weight $a/x_1$. |
| Idle direction | A further differentiation direction in a lift. Its budget charges an archimedean size estimate less the guaranteed divisibility. This explains why `one_lift_height` can repay that cost. |
| Exceptional prime | An inert prime $p$ with $p\not\equiv\pm1\bmod m$ for which the order of $-p$ modulo $q_0$ is odd and at most $\lceil\log_p m\rceil$. It is where two $a$-places can collide in the local count. [Definition and collision condition](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/New/UpperBound/Size/ShortColumns.lean#L126-L140) |
| Filling | `New.Filling` packages the levels, local systems and size assumptions. “Filling” in the argument also describes what the second moment proves about translates of Poincaré series spreading over the target. Offer both `filling` and `good_poincare_spread`. [Filling data](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/New/Spanning/Unfolding/Setup.lean#L52-L74) |

**Acceptance example.** Let an author attach a scoped glossary entry to a symbol or phrase and resolve a backticked Lean name against the originating module and package. A unique match can open its Blueprint card. Ambiguous names need an explicit target. These display links should leave the upstream Markdown bytes, source binding and all 332 audited edges unchanged. [Upstream glossary](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/GUIDE.md#L56-L122)

## 2.C · Importance tiers and progressive disclosure

The full graph paints 115 nodes green with both a formalized statement and a formalized-with-ancestors proof status. The remaining node, `half_plane_statement`, is a statement-only attachment with a white fill. The 201 native observations pass. On the short-forms page all three declaration panels repeat successful verification. That evidence answers “what has Lean checked?” while the reader choosing between the main inequality and a Gram-matrix lemma needs to know which to read first. [Spine audit](scripts/audit_spine.py) · [Short-forms chapter](GRHBlueprint/Chapters/ShortAndEnough.lean)

Here is a proposed assignment for all 116 nodes. **Main (6)** opens the book on the five `public_*` theorems and `main_inequality`. **Pillar (19)** shows the bridges that carry the argument. **Supporting (63)** supplies the ordinary proof steps when an argument is expanded. **Technical (28)** opens on request. The table enumerates the pillar and technical labels. Every other label except the six main results is supporting.

| Group | Pillar | Technical |
| --- | --- | --- |
| Public conclusions | `grh_half_plane` | — |
| Analytic reduction | `one_sided_bound`, `one_sided_criterion`, `zero_orders_eq` | `count_error_integral`, `eventually_exists_data_scales`, `log_deriv_mean_growth`, `prime_remainder_cutoff`, `prime_remainder_log_variation`, `prime_remainder_window` |
| Main inequality | — | — |
| Upper bound (A) | `short_span`, `short_index`, `seesaw_identity`, `composite_lift_local_divisibility`, `composite_lift_archimedean_size` | `good_projection_integral`, `good_projection_size`, `marked_frobenius_cycle`, `marked_hecke_product_colength` |
| Spanning (B) | `enough_forms`, `good_poincare_spread` | `poincare_amplitude_blocks`, `spanning_target_dimension`, `spanning_target_positive` |
| Lower bound (C) | `long_forms`, `chain_determinant_factorization`, `exchange_identity`, `one_lift_height`, `regular_twists_exist` | `chain_gram`, `exchange_square` |
| Data and prime sums | `eventually_exists_data`, `total_remainder_eq` | `b_place_count`, `construct_admissible_choices`, `direction_amount_bounds`, `exists_sparse_places`, `main_amount_lower`, `prime_windows` |
| Lattices and heights | `covolume_add_index_nonneg` | `colength_comp`, `colength_of_det`, `colength_trans`, `height_scaled_gram`, `index_le_card_mul`, `index_le_sum_elim`, `onto_up_to_colength_prod` |

**Acceptance example.** At the main inequality, reveal the three pillars first. Following a reference can still open a technical target directly. A compact trust summary can expand to each native check and its axioms. Keep missing or failed evidence visible at every tier.

## 2.B · Scoped graphs and two reading orders

At 1440 × 900 in Chromium the full graph had 116 nodes and 332 edges. At the default 8-pixel label size, 28 node boxes intersected the canvas. “Show whole graph” fit all 116 at 1.12 pixels per label font. The group overview fit seven tabs and eleven arrows at a 24-pixel label size. Three details matter for this proof.

- **The main inequality disappears from the overview.** The manifest and group query assign it to `central_inequality`. VBP’s graph offers Full Graph, Group View and seven focused views for eight declared groups. Its group filter requires more than one child. Six of the seventeen distinct cross-group arrows touch the singleton and disappear, including the three pillars feeding the main inequality. Keep an authored singleton visible as a node or group. [VBP group filter](https://github.com/leanprover/verso-blueprint/blob/7b227808f481e9766884c701e6f9a0481dfe32f8/src/VersoBlueprint/Graph.lean#L688-L690)
- **Focus loses boundary edges.** The upper-bound view fits its 16 nodes and 26 internal edges. The full graph also shows `main_amount → short_span`. Offer an external-prerequisite link at that boundary. In Group View, hovering the upper-bound tab docked a 16-node preview over its center. It stayed after pointer exit and intercepted a click at the center. Focusing the tab and pressing Enter opened the scope. Leave a pointer target exposed or let the reader dismiss the panel before selecting a group.
- **Direction and reading order serve different purposes.** Switching the upper-bound graph from top-to-bottom to left-to-right changed fitted label sizes from 8.86 to 10.37 pixels. Its edges and the book’s navigation stayed the same. Even the group graph has a two-way pair. `remainder_at_data` uses `admissible_data`, while `prime_sum` uses `lambda_k_residue_class` in the other group. The underlying declaration graph is acyclic. [Book order](GRHBlueprint/Blueprint.lean) · [Verified dependencies](scripts/wave1_spine.json)

**Acceptance example.** Offer **Story** and **Prerequisites** in the contents and previous/next navigation. In Story, Theorems A and B introduce their upper-bound and spanning arguments. In Prerequisites, those arguments precede them. This book admits the following order across all 34 directed chapter dependencies:

`LatticeFoundations → PrimeRemainders → TwistedLattice → AdmissibleData → PrimeSums → UpperBound → Spanning → LowerBound → ShortAndEnough → LongForms → MainInequality → OneSidedBound → CriticalLine`.

Derive the prerequisite order from declaration edges, using authored order to break ties between independent choices. Keep the current node, stable URL and browser Back behavior when switching. Projects with cyclic chapter or group aggregates can still offer a declaration-level prerequisite order. The switch should change the reading route while preserving the proof evidence.
