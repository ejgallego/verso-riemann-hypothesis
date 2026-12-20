# VBP UX friction on the Riemann Hypothesis Blueprint

A reader can now start at the five public conclusions and follow prose links through 13 chapters. The 116 declarations have 189 statement dependencies and 139 additional proof dependencies. This log records where reading the proof diverges from inspecting its Lean evidence. The sections follow the reader-experience priorities A, D, C, then B. The current build uses Lean `v4.37.0-rc2`, Verso Blueprint `60a33ff3` and the community proof `9b603cc6173`. The original Chromium measurements below used the Storyteller build under `/rh-bp/`. [Book source](GRHBlueprint/Blueprint.lean) · [Declaration and edge catalog](scripts/wave1_spine.json)

## 2.A · A textbook statement beside the adopted docstring

Following the half-plane pilot on `60a33ff3`, all 26 Readers across 13 chapters put the reviewed Verso statement on the card. Compare renders its math and keeps the Lean signature and original docstring separate. The Lean mark offers Docstring as the extra layer. The 88 adopted headlines still supply their rendered Markdown to their Docstring panels. The adapter checks VBP’s headline adoption marker before copying anything.

At the earlier pin, 114 statements used the declaration’s own Lean docstring and two used explicit Verso prose. In a disposable copy of the real `upper_chain_datum` block, adding a sentence inside the block while keeping `leanDocstring` made elaboration fail with “An adopted docstring and an explicit Verso body compete for the default statement”. A paragraph before the block works on the chapter page. Following a reference from another chapter opens the adopted statement without that paragraph. [VBP elaborator](https://github.com/leanprover/verso-blueprint/blob/7b227808f481e9766884c701e6f9a0481dfe32f8/src/VersoBlueprint/Informal/Block.lean#L266-L274)

| Node | What a reader needs when following a link |
| --- | --- |
| `short_ramified_span` and `short_span` | The first promises spanning by integral ramified forms whose values under every field automorphism have squared norms at most `B = exp D.errorUnit`. Naming the allowance $f a(\log b)^3$ makes it possible to recognize its next occurrence. Theorem A(a) then bounds lifted norms simultaneously over translates and field automorphisms, with the larger fourth-power allowance. Its Chromium card contained 13 distinct `D.*` names and needed 412 pixels of content in a 354-pixel scroll area. [Error unit](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/Data/AdmissibleData.lean#L276-L277) · [Theorem A](GRHBlueprint/Chapters/ShortAndEnough.lean) |
| `upper_chain_datum` | The finite coefficients in `New.Data.IsChainDatum` assemble translates of the vacuum into a jointly invariant tensor. The support and integrality conditions apply at finite places. The bound on the sum of absolute values after each field automorphism applies when the twist has empty ramification set. The latter two sentences would give a reader a way into the exact conditions in the 550-character preview. [Formal predicate](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Objects/Columns.lean#L1006-L1016) |
| `public_primitive_zeros` and `public_rh` | One docstring refers to `LFunction_eq_zero_re`. The other names Mathlib’s Riemann Hypothesis. At the point of use the reader needs the positive modulus, primitive character and **open** strip for the first, and the pole and negative-even exceptions for zeta in the second. The chapter already supplies those quantifiers. [Public conclusions](GRHBlueprint/Chapters/CriticalLine.lean) · [Formal statements](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Statements.lean) |

**Acceptance example.** Open the primitive-character link from the landing page. Show the consumer’s quantified reading and the exact adopted statement, each with a visible author/source, in the chapter, hover and standalone preview. Preserve the formal declaration’s source binding and byte verification. A correction to the reading should invalidate reviews of that reading while retaining valid evidence for the unchanged native declaration.

## 2.D · Hyperlinked reading and a glossary

A prose `bpref` can take the reader from an estimate to a checked definition without adding a mathematical dependency. The landing-page link to `main_amount_nonneg` opens the nonnegativity statement and navigates to its exact anchor. Inside the adopted `prime_remainder` statement, however, the rendered body has 12 `<code>` spans and zero anchors. `lambdaKResidueClass`, `logDerivMean` and `eventually_abs_primeRemainder_exp_le_inv_pow` all have nodes in this book. The `admissible_data` docstring likewise names `New.eventually_exists_data` in plain code. [Prime remainder source](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/Zeros/PrimeError.lean#L54-L77) · [Data chapter](GRHBlueprint/Chapters/AdmissibleData.lean)

| Glossary entry | What the popup should explain |
| --- | --- |
| $R_q(x)$ | The weighted sum of $\lambda(n)(1/n-1/x)$ for $1\le n\le x$, less $\log x/\varphi(q)+c_q$. The notation suppresses the prime $d$ used in the weight. Link to `prime_remainder` and distinguish it from `total_remainder`, the remainder of an admissible datum. |
| $a$-places and $b$-places | The $a$-places have class $1\bmod q_0$. The $b$-places form a sparse chosen subset of class $-1\bmod q_0$ and have weight $b=a/x$. The other places have weight $a/x_1$. |
| Idle direction | A further differentiation direction in a lift. Its budget charges an archimedean size estimate less the guaranteed divisibility. This explains why `one_lift_height` can repay that cost. |
| Exceptional prime | An inert prime $p$ with $p\not\equiv\pm1\bmod m$ for which the order of $-p$ modulo $q_0$ is odd and at most $\lceil\log_p m\rceil$. It is where two $a$-places can collide in the local count. [Definition and collision condition](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Size/PrimeMeasures.lean#L112-L124) |
| Filling | `New.Filling` packages the levels, local systems and size assumptions. “Filling” in the argument also describes what the second moment proves about translates of Poincaré series spreading over the target. Offer both `filling` and `good_poincare_spread`. [Filling data](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Spanning/Unfolding/Setup.lean#L61-L83) |

**Acceptance example.** Let an author attach a scoped glossary entry to a symbol or phrase and resolve a backticked Lean name against the originating module and package. A unique match can open its Blueprint card. Ambiguous names need an explicit target. These display links should leave the upstream Markdown bytes, source binding and all audited edges unchanged. [Upstream glossary](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/GUIDE.md#L56-L124)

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
- **Direction and reading order serve different purposes.** Switching the upper-bound graph from top-to-bottom to left-to-right changed fitted label sizes from 8.86 to 10.37 pixels. Its edges and the book’s navigation stayed the same. The group graph has arrows in both directions between ‘Analytic reduction’ and ‘Data and prime sums’. `remainder_at_data` uses `admissible_data`, while `prime_sum` uses `lambda_k_residue_class`. The underlying declaration graph is acyclic. [Book order](GRHBlueprint/Blueprint.lean) · [Verified dependencies](scripts/wave1_spine.json)

**Acceptance example.** Offer **Story** and **Prerequisites** in the contents and previous/next navigation. In Story, Theorems A and B introduce their upper-bound and spanning arguments. In Prerequisites, those arguments precede them. This book admits the following order across all 34 directed chapter dependencies:

`LatticeFoundations → PrimeRemainders → TwistedLattice → AdmissibleData → PrimeSums → UpperBound → Spanning → LowerBound → ShortAndEnough → LongForms → MainInequality → OneSidedBound → CriticalLine`.

Derive the prerequisite order from declaration edges, using authored order to break ties between independent choices. Keep the current node, stable URL and browser Back behavior when switching. Projects with cyclic chapter or group aggregates can still offer a declaration-level prerequisite order. The switch should change the reading route while preserving the proof evidence.

## Figures and front matter · F1–F5

- **F1 · Figures attached to nodes (2.A).** This book uses a local figure extension. The seesaw diagram appears in its chapter, while following `seesaw_identity` from the short-forms chapter opens a card without it. A directive such as `:::figure "seesaw" (for := "seesaw_identity")` could provide a numbered `bpref` target and render the figure with the node in its chapter, hover card and standalone preview. [Figure extension](GRHBlueprint/Diagrams.lean)
- **F2 · Checkable content inside figures.** The cancellation allowance $20\log(1+2b^2) f a(\log b)^3$ and the exchange count $m^2$ are drawn from text supplied by this project. The declaration audit does not bind those glyphs to Lean. The local figure audit checks painted allowances and their subscripts against an independent specification. A figure-level `(uses := "main_inequality")` could expose the cited node as display metadata. A checked constant would still need a native binding, and freehand figures could carry an illustrative label. Display citations need no new statement or proof edges. [Cancellation source](GRHBlueprint/Diagrams/Proof.lean) · [Exchange source](GRHBlueprint/Diagrams/Paths.lean)
- **F3 · Theme-aware color and export.** The figure wrapper now uses the #509 surface, panel-border, radius, and muted-text tokens. Illuminate still paints the scene palette, so a future dark theme also needs suitable stroke and fill colors. The local TeX renderer emits the title, description and caption as text. A future PDF figure renderer should keep that text fallback. [Palette](GRHBlueprint/Diagrams/Drawing.lean) · [Figure renderer](GRHBlueprint/Diagrams.lean)
- **F4 · Groups and reading positions (2.B / 2.C).** The eight authored dependency groups are visible through the graph and its group metadata. The table of contents lists chapters in a flat sequence, and the roadmap’s three reading tiers are prose. A small landing map or grouped contents could expose those choices. Default to Story and show both positions when changing order, for example “Ch. 5 of 13 · Prerequisites step 6”. [Authored groups and roadmap](GRHBlueprint/Blueprint.lean)
- **F5 · Linkable front matter.** Landing headings such as “Why three estimates give a prime bound” are bold paragraphs without a shareable anchor. Give front matter navigable headings that preserve the existing hierarchy and URLs of the `{include}` chapters. [Landing source and includes](GRHBlueprint/Blueprint.lean)

## Visual refresh and realization display at `e2e042fc`

| Observation | Suggested VBP change |
|---|---|
| U1. For 114 of 116 nodes the statement adopts the declaration’s docstring. Expanding the Lean panel repeats that text below its signature. | When adoption binds those two texts, show the signature and a short adoption note in the panel. |
| U2. Monospace formulas inherit italics from theorem statements. | Set code spans upright within italic statements. |
| U3. The header, Lean panel, and Realizations card repeat success indicators for the half-plane theorem. | Fold simple single-declaration status into the Lean panel and keep the detailed card for readers comparing realizations. |
| U4. The desktop Realizations card wraps the final letter of `LFunction_ne_zero_of_half_lt_re` onto its own line. | Give the name column more width and prefer breaks at underscores. |
| U5. The public half-plane proof and statement select the same declaration. Compare opens one pane containing its name. | Explain that Lean checks the declaration against its own type and show the signature in that pane. |
| U6. The original-source popup repeats the internal document ID and prints the path and lines as text. | Use the registered title and link the line range to its pinned GitHub source. The Lean panel already resolves that destination. |
| U7. Some theorem headers identify membership with the word “group”. | Show the group title, such as “Public conclusions”, and link it to the focused graph. |
| U8. Group View shows seven of eight groups. Filtering the singleton main inequality removes the arrows into it from the pillars. | Retain singleton groups as destinations in the overview. |
| U9. The proof spine now provides project-local SVG chapter links. | Support named, keyboard-accessible link regions for chapter and node targets in a reusable figure directive. |

The relation-count chips, kind-and-location line, and collapsible signature-first panel work well together. [Half-plane realization and provenance](GRHBlueprint/Chapters/CriticalLine.lean) · [Figure renderer](GRHBlueprint/Diagrams.lean)

## Reader reviews at `8f732f63`

| Observation in the eight-node pilot | Proposed change |
|---|---|
| R1. A Reader statement can show “not assessed” immediately above “reviewed by Astra”. Its page also counts it among the unassessed. The first status concerns machine checking of prose, the second a human review of its correspondence. | Label the Reader text as prose and roll the current correspondence review up to the card. In the page summary, count reviewed Reader statements and cards that fall back to Lean separately. |
| R2. Selecting Reader replaces the theorem’s formal-check badge with a question mark. The Lean proof and its axiom footprint still apply. | Keep the formal status visible and put the view selection in its own control. |
| R3. The Markdown view displays “not assessed” for a docstring that capture verified byte for byte. | Show the declaration name and “source-verified docstring”. Keep the mathematical correspondence review separately identifiable. |
| R4. In the comparison dialog, side-by-side panes display hard-wrapped source in a fixed-width font. The main inequality’s scale hypotheses are hard to read this way. | Soft-wrap prose to each pane, use proportional text, and offer rendered Markdown with a source toggle. Changing viewport widths should require no edits to reviewed bytes. |
| R5. The comparison says who reviewed it. The recorded explanation includes details such as checking both strip bounds or the sign and fifth logarithmic power in the main inequality. | Show the explanation on demand with its binding digest and the review date when recorded. |
| R6. Correspondence can bind a native type. With fixed docstrings, changing a theorem signature, the body of a named proposition in that signature, or a structure field made the corresponding native review stale. An equivalent proof-body edit kept the theorem-statement review current. A native-only comparison dropped the Markdown choice. The pilot therefore targets both Lean and the adopted docstring. This also makes a docstring edit stale the review. The chain datum uses the structure’s implementation role. The native comparison pane currently shows the declaration name. | Display the compiled signature or structure fields in that pane, including a way to unfold named propositions. A reader can then inspect what the review covered alongside the prose and its original docstring. |
| R7. The Reader pane repeats the filename. The “+2” selector leaves the available views implicit, and plain text makes the squared lift norm in Theorem A(a) difficult to typeset. | Show the filename once, label the selector with the current view, and support Reader documents with rendered math. |

Keep the chapter-wide view setting, per-card override, reset, and fallback to Lean. Together they let a reader follow the eight reviewed texts while still opening any of the other declarations. [Pilot claims and review explanations](GRHBlueprint/Realizations.lean)

## Requirement evidence and links at `b179ca25`

All eight Reader correspondences have a shareable address on their chapter page. Opening the link shows the Reader text, its checked Lean declaration, the adopted Markdown, and the requirement that binds the review. The evidence now shows Astra’s recorded rationale alongside “Astra approves · selected” and the met requirement. The realizations query also reports whether the judgment is current. For example, the main-inequality note identifies the four scale inequalities and the fifth logarithmic power. This supplies the review explanation requested in R5. The comparison names the native declaration. Its expanded Lean card supplies the signature. [Authored reviews](GRHBlueprint/Realizations.lean)

On narrow screens each pilot card offers a row of Lean, Markdown and Reader choices with status indicators. At 390 px the choices support Tab followed by Space or Enter. Right Arrow leaves focus and selection in place, which makes the radio row harder to use from a keyboard. At 768 and 1440 px the card keeps its menu. The “Why not complete?” explanation distinguishes a prose realization with no checking requirement from a completed correspondence whose selected review covers that prose. For a Reader text the reason is `no-requirements`. Its comparison opens by address on the owning chapter, for example `#bp-compare=main_inequality%2Fmain_inequality.readerCorrespondence`. [VBP realization display](https://github.com/leanprover/verso-blueprint/blob/b179ca251bc041404dba1a07b8d78dc8d480eb7d/doc/MANUAL.md)

## Reader comparisons at `391c6c49`

At the half-plane theorem, the Reader choice now says **reviewed against Lean**. The comparison shows **via its link** on the Reader and the adopted Markdown. Both point to the same completed correspondence. The native Lean statement has its own check, and the proof has its own axiom record. The display records the correspondence in `checkedThrough` and omits the linked prose from “Why not complete?”. This resolves the conflicting Reader labels reported in R1. The Markdown badge identifies the correspondence review. Its source-document binding remains the evidence for the exact docstring bytes.

For the main inequality, the comparison puts the attached Lean signature beside the Reader’s estimate and the rendered Markdown docstring. This makes the hypotheses and factors of the bound inspectable in the same dialog (R4, R6). Prose wraps in the proportional text font, while Lean keeps code formatting. The signature still names the predicates it uses. For example, inspecting the content of the named half-plane proposition requires following its definition. In the chain datum comparison the native target is the structure implementation.

On a narrow card the three view choices form one keyboard tab stop. Arrow keys move focus and change the selected view. The chapter-wide view control uses the same interaction. Long names can break after a dot or underscore. [Display implementation and keyboard behavior](https://github.com/leanprover/verso-blueprint/commit/391c6c493134d738d1a0bc96ff85e46be6dcf6ce)

Two details surfaced in Chromium with the original 21 Readers. Opening the chain datum’s Lean implementation copied its “Extends” and “Fields” heading IDs into the comparison. The chapter and comparison then had the same two IDs. At that pin the book assigned a fresh heading ID to each copy and updated its accessible label. At 390 px the linked badge also cut off “reviewed against Lean” in both prose choices. The book let those two badges wrap.

## Reader comparisons at `60a33ff3`

VBP’s typed popups now assign distinct heading IDs. With the consumer module disabled, Chromium found exactly one heading per “Extends” and “Fields” group in both the comparison and the standalone Lean implementation for `upper_chain_datum`. Each group pointed to its own heading. We removed the ID rewrite.

On cards led by a docstring, the [comparison adapter](GRHBlueprint/comparison-preview.mjs) gives the Docstring side its rendered Markdown. Without it, the chain datum showed literal backticks. At 390 px, removing the [inline code wrapping rules](GRHBlueprint/Site.lean) made `prime_remainder`, `filling_data` and `exchange_square` need 440, 521 and 555 px respectively inside a 356 px card.

The half-plane card has a different headline. Its separate Docstring view loads the original Markdown file. The adapter applies VBP’s prose wrapping to the file so that a 686 px line fits the 306 px comparison pane on mobile. The source still shows the bold markers. A native formatted Docstring view independent of the headline would remove the need to choose between raw Markdown and a local renderer.
