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

:::theorem "short_span" (lean := "New.Data.span_short_integralRamified_eq_top") (leanDocstring := "New.Data.span_short_integralRamified_eq_top") (uses := "admissible_data")
:::

:::proof "short_span"
The short forms span the source, so it suffices to bound the lifts of a short form $`\varphi`. The
values of $`\iota_1 z`, for $`z = c_{ss}^{-1}\mathcal{P}\varphi`, are bounded by the sizes of
$`\varphi` and of the chain. The passage from $`z` to the target form
$`y = \#\bar G \cdot e_0 s z` adds $`x^{99}` to the logarithmic bound. The positive rational
number $`c_B` adds $`2 \log c_B` to it, and the gains cancel.
:::

:::theorem "short_index" (lean := "New.Data.indexLe_normalizedPoincare") (leanDocstring := "New.Data.indexLe_normalizedPoincare") (uses := "admissible_data, target_lattice, index_le")
:::

:::proof "short_index" (uses := "index_le_card_mul")
Group the family by translate. Adding the bounds for the groups gives an upper bound for the
whole family.
:::

:::theorem "enough_forms" (lean := "New.Data.enough_forms") (leanDocstring := "New.Data.enough_forms") (uses := "admissible_data")
:::

:::proof "enough_forms"
The target has positive dimension. For $`\varepsilon = (8b^2)^{-1} < 1/16`, few translates of the
image of all source forms span the target up to a missing fraction of at most
$`16\varepsilon = 2/b^2`. Passing to
the ramified forms loses at most their codimension for each translate, in total at most
$`(2/b^2) d_T`.
:::
