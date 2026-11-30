import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstring of `New/Reduction/ShortAndEnough.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Informal

#doc (Manual) "Short forms and enough forms" =>

The source consists of ramified forms on the Hermitian space $`X_0`, whose rank is $`k = r + 1 - m`.
The space of target forms has complex dimension $`d_T`. The translates $`s\mathfrak{p}` ({name}`New.Data.normalizedPoincare`) of a fixed map
$`\mathfrak{p}` from the source to the target are indexed by the finite group
$`\bar G = \prod_w \mathrm{GL}_r(\mathbb{F}_w)` ({name}`New.Data.chosenGL`), the product over the chosen
places $`w` above the two level primes $`p_0` and $`p_1`, where $`\mathbb{F}_w` is the residue
field at $`w`. Theorems A and B say that the source is
spanned by integral forms $`\varphi` whose images $`s\mathfrak{p}\varphi` have short lifts
$`\Theta_1 s\mathfrak{p}\varphi`, that these images have small index, and that the images of few
translates span almost all of the target.

:::theorem "short_span" (lean := "New.Data.span_short_integralRamified_eq_top") (leanDocstring := "New.Data.span_short_integralRamified_eq_top") (uses := "admissible_data, main_amount, total_remainder, ramified_source_forms")
:::

:::proof "short_span" (uses := "short_ramified_span, upper_chain_datum, composite_lift, composite_lift_archimedean_size, good_projection_size, seesaw_identity, allowed_loss_budget")
Use the ramified generators whose values are integral at every finite embedding and have
conjugate squared norms at most $`\exp(D.\mathrm{errorUnit})`. For each such generator
$`\varphi`, the normalized seesaw identity identifies the untwisted lower lift of
$`c_{ss}^{-1}\mathcal P\varphi` with the upper composite lift. Its pointwise log squared norm is
at most $`\mathrm{main}-m\,\mathrm{rem}+2\sum_p\mathrm{gain}(p)\log p+2D.\mathrm{errorUnit}`,
where the sum runs over the small non-split primes. The good projection and translate pass to
the class sum, adding at most $`x^{99}`.

The rational factor $`c_B` contributes $`2\log c_B` to the log squared norm. Its exponents are
the negatives of $`\lfloor\mathrm{gain}(p)-\mathrm{allowedLoss}(p)\rfloor`. The weighted loss
budget and rounding bound give
$`\log c_B\le -\sum_p\mathrm{gain}(p)\log p+D.\mathrm{errorUnit}+b`. The gains cancel, and
$`x^{99}+4D.\mathrm{errorUnit}+2b\le f a(\log b)^4` gives the asserted bound on the same
spanning family.
:::

:::theorem "short_index" (lean := "New.Data.indexLe_normalizedPoincare") (leanDocstring := "New.Data.indexLe_normalizedPoincare") (uses := "index_le, admissible_data, target_lattice, ramified_source_forms")
:::

:::proof "short_index" (uses := "index_le_card_mul, composite_lift_local_divisibility, allowed_loss_budget, index_le_of_colength, good_projection_integral, seesaw_identity")
First fix one translate $`s` and one finite embedding at a prime $`p`. Local divisibility gives
a module $`S` with colength dividing $`p^j` in the integral source module, where
$`j\le\mathrm{allowedLoss}(p)\dim_{\mathbb C}D.\mathrm{SourceForm}`. For its ramified members,
the same $`S` works for every twist whose modulus has norm prime to $`p`. Apply the normalized seesaw
identity for each such twist. The factor $`c_B` removes the integral part of the guaranteed
valuation, leaving an integral lower lift. The normalized good projection preserves this
integrality, so the images of the ramified members of $`S` are integral vectors of the target
lattice at the chosen embedding.

Pull back the colength relation along the inclusion of ramified forms and push it forward
through $`s\mathfrak p`. The weighted sum of the allowed losses and the inequality
$`\dim_{\mathbb C}D.\mathrm{SourceForm}\le 2\dim_{\mathbb C}\mathrm{src}` give the asserted
index bound for a single translate. Assign each member of the given family to a translate
whose image contains it. The index bound for the union adds the bounds for these groups.
:::

:::theorem "enough_forms" (lean := "New.Data.enough_forms") (leanDocstring := "New.Data.enough_forms") (uses := "admissible_data, ramified_source_forms")
:::

:::proof "enough_forms" (uses := "spanning_target_positive, few_normalized_translates")
The target has positive dimension. For $`\varepsilon = (8b^2)^{-1} < 1/16`, few translates of the
image of all source forms span the target up to a missing fraction of at most
$`16\varepsilon = 2/b^2`. Passing to
the ramified forms loses at most their codimension for each translate, in total at most
$`(2/b^2) d_T`.
:::
