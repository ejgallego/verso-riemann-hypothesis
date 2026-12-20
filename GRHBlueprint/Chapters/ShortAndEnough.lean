import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Theorems A and B lead with reviewed Verso statements and retain their
declarations’ docstrings. Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstring of `New/Reduction/ShortAndEnough.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Informal

#doc (Manual) "Short forms and enough forms" =>

The {bpref "main_inequality"}[main inequality] needs a large independent family of target
forms with two bounds on the same family. {bpref "short_span"}[Theorem A(a)] gives integral
source generators such that every translated image has a short untwisted lift after every
field automorphism of $`\mathbb{C}`. {bpref "short_index"}[Theorem A(b)] bounds the cost of making
combinations of these images integral. {bpref "enough_forms"}[Theorem B] finds few translates
of the source image that together span almost all of the target.

Fix {bpref "admissible_data"}[admissible data] $`D`. The source $`\mathrm{src}` consists of
{bpref "ramified_source_forms"}[ramified forms] on the Hermitian space $`X_0` of rank
$`k=r+1-m`. The target consists of the good forms on $`Y_0` and has complex dimension $`d_T`.
The finite group $`\bar G=\prod_w \mathrm{GL}_r(\mathbb F_w)` acts on principal-level forms on
$`Y_0`. The product runs over the chosen places above $`p_0` and $`p_1`, the two primes of
the principal level. The source also has a level condition at $`N`. Here $`\mathbb F_w` is the
residue field at $`w`. Write $`\mathcal P` for the Poincaré map and $`e_0` for the
projection onto the good forms. For $`s\in\bar G` the normalized map is
$$`s\mathfrak p=c_B c_{ss}^{-1}|\bar G|e_0 s\mathcal P.`
The common constant $`c_{ss}\ne0` comes from the {bpref "seesaw_identity"}[seesaw identity]. The
positive rational factor $`c_B` uses the guaranteed divisibility at the finite primes. The
{bpref "target_lattice"}[target lattice] tests integrality by lifting with $`\Theta_\vartheta`.
At a finite embedding over $`p`, the allowed $`m`-fold twists have modulus norm prime to $`p`.
Write $`\Theta_1` for the untwisted lift.

Here $`f` counts the infinite places, $`a=xb` is the long order, and $`m` is the number of lifts.
Write $`D_X` for the complex dimension of the full source space. The
{bpref "main_amount"}[main amount] $`M` is $`mk` times the difference of the archimedean and
finite-place contributions for one direction. The {bpref "total_remainder"}[total remainder] $`R`
measures the excess of the prime sums at the $`a`-places over their expected main terms.
At a prime $`p` write $`g_p` for the requested valuation gain and $`e_p` for the allowed loss,
so the local lift estimate seeks valuation at least $`g_p-e_p`. The budget for the weighted
losses is $`S_3=f a(\log b)^3`.

:::theorem "short_span" (lean := "New.Data.span_short_integralRamified_eq_top") (leanDocstring := "New.Data.span_short_integralRamified_eq_top") (uses := "admissible_data, main_amount, total_remainder, ramified_source_forms") (parent := "upper_bound")
For any admissible data, the complex space of ramified source forms is spanned
by forms $`\phi` satisfying two conditions. First, $`\phi` is integral at every
$`\ell`-adic place of $`\mathbb C` for every prime $`\ell`. Second, for every
element $`s` of the chosen finite group $`\bar G` and every field automorphism
$`\sigma` of $`\mathbb C`,
$$`\begin{aligned}
&\|\Theta_1(P_s\phi)\|_\sigma^2\\
&\quad\le\exp\bigl(M-mR+f a(\log b)^4\bigr).
\end{aligned}`

Here $`P_s=s\mathfrak p` is the normalized Poincaré map and $`\Theta_1` is the
chain of $`m` untwisted lifts. Compute the norm from the lift coordinates after
applying $`\sigma`. The main amount is $`M` and $`R` is the total prime-sum
remainder at the $`a`-places. The number of infinite places is $`f`,
the long order is $`a=xb` and the weight at the $`b`-places is $`b`.
:::

:::proof "short_span" (uses := "short_ramified_span, upper_chain_datum, composite_lift, composite_lift_archimedean_size, good_projection_size, seesaw_identity, allowed_loss_budget")
Start with the {bpref "short_ramified_span"}[short ramified generators]. They are integral at
every finite embedding, and their squared norms after every field automorphism of $`\mathbb{C}`
are at most $`\exp(S_3)`.
For each generator $`\varphi`, the {bpref "seesaw_identity"}[seesaw identity] identifies the
untwisted lower lift of $`c_{ss}^{-1}\mathcal P\varphi` with the
{bpref "composite_lift"}[upper composite lift] for an untwisted
{bpref "upper_chain_datum"}[chain datum]. The
{bpref "composite_lift_archimedean_size"}[size estimate for that lift] bounds its pointwise
squared norm by an exponential with exponent
$`M-mR+2\sum_p g_p\log p+2S_3`, where
the sum runs over the non-split primes below the cut-off $`x_1`. The
{bpref "good_projection_size"}[size bound under good projection] passes from this pointwise
estimate to the class sum for the good translate, adding at most $`x^{99}`.

At each non-split prime below $`x_1` and at the level prime $`N`, the exponent in $`c_B` is
$`-\lfloor g_p-e_p\rfloor`. The
{bpref "allowed_loss_budget"}[weighted loss budget] and the rounding bound give
$`\log c_B\le -\sum_p g_p\log p+S_3+b`, with the same sum as
above since the gain at $`N` vanishes. Multiplication by $`c_B` adds $`2\log c_B` to the
exponent in the bound for the squared norm after every field automorphism. The two gain
sums cancel. Finally
$`x^{99}+4S_3+2b\le f a(\log b)^4` gives the claimed bound on the original
spanning family.
:::

Shortness controls the images at infinity. To use the same images in the comparison,
the next estimate starts with their integral source preimages and bounds the finite-place cost
of making the images integral.

:::theorem "short_index" (lean := "New.Data.indexLe_normalizedPoincare") (leanDocstring := "New.Data.indexLe_normalizedPoincare") (uses := "index_le, admissible_data, target_lattice, ramified_source_forms") (parent := "upper_bound")
For admissible data, let $`T` be any finite subset of the chosen group $`\bar G`
and $`y` a finite family of target forms. For each $`y_i` suppose there are
$`s\in T` and a ramified source form $`\phi`, integral at every $`\ell`-adic place
of $`\mathbb C` for every prime $`\ell`, such that $`y_i=P_s\phi`.
Here $`P_s=s\mathfrak p` is the normalized Poincaré map. Both $`s` and $`\phi`
may vary with $`i`.

Then the logarithmic index of $`y` in the target lattice is at most
$$`|T|\cdot\dim_{\mathbb C}(\mathrm{src})\cdot 2 f a(\log b)^3.`
Here $`\mathrm{src}` is the ramified source space, $`f` counts the infinite
places, $`a=xb` is the long order and $`b` is the weight at the $`b`-places.

This means that we can choose nonnegative losses $`e(\ell)` so that
$`\sum_{\ell\in S}e(\ell)\log\ell` is at most this bound for every finite set
$`S` of primes. At each $`\ell`-adic place, some square matrix over the local
integer ring has determinant of valuation at most $`e(\ell)` and combines the
family into forms whose lifted images are integral there for every $`m`-fold
twist with modulus norm prime to $`\ell`. The same matrix works for all those
twists, where $`m` is the number of lifts.
:::

:::proof "short_index" (uses := "index_le_card_mul, composite_lift_local_divisibility, allowed_loss_budget, index_le_of_colength, good_projection_integral, seesaw_identity")
Fix one translate $`s` and one finite embedding at a prime $`p`. The
{bpref "composite_lift_local_divisibility"}[local divisibility theorem] gives a module $`S`
with {bpref "colength_dvd"}[colength dividing] $`p^j` in the integral source module,
where $`j\le e_p D_X`. On its ramified members, the same $`S` works for every twist whose
modulus has norm prime to $`p`. Apply the
{bpref "seesaw_identity"}[seesaw identity] for each such twist after dividing the Poincaré
image by $`c_{ss}`. The factor $`c_B` removes the integer part of the guaranteed valuation.
The {bpref "good_projection_integral"}[integrality of the normalized good projection] then
makes the images of the ramified members of $`S` into
{bpref "integral_vectors"}[integral vectors of the target lattice] at this embedding.

Pull back the colength relation along the inclusion of ramified forms and push it forward
through $`s\mathfrak p`. To {bpref "index_le_of_colength"}[bound the index from the colengths],
sum the local exponents weighted by $`\log p`. The
{bpref "allowed_loss_budget"}[weighted loss budget] and
$`D_X\le 2\dim_{\mathbb C}\mathrm{src}` bound the index
for a single translate by $`2S_3\cdot\dim_{\mathbb C}\mathrm{src}`. Assign each
member of the family to a translate whose image contains it and
{bpref "index_le_card_mul"}[add the index bounds over the translates].
:::

:::theorem "enough_forms" (lean := "New.Data.enough_forms") (leanDocstring := "New.Data.enough_forms") (uses := "admissible_data, ramified_source_forms") (parent := "second_moment")
For admissible data, the complex target space has dimension $`d_T>0`.
Write $`d_{\mathrm{src}}` for the complex dimension of the ramified source
and $`P_s=s\mathfrak p` for the normalized Poincaré map for $`s` in the
chosen finite group $`\bar G`. There is a finite subset $`T\subseteq\bar G` with
$$`|T|\,d_{\mathrm{src}}\le 5d_T\log(1+2b^2)`
such that the complex span of the images of the ramified source under the
maps $`P_s` for $`s\in T` has dimension at least $`(1-4/b^2)d_T`.
Here $`b` is the weight at the $`b`-places.
:::

:::proof "enough_forms" (uses := "spanning_target_positive, few_normalized_translates")
The {bpref "spanning_target_positive"}[target has positive dimension], and the second moment
gives {bpref "good_poincare_spread"}[spreading] for the full source. If the current span fills a
fraction $`\alpha` of the target and $`1-\alpha>2/b^2`, some translate adds at least
$`\tfrac25(1-\alpha)D_X` dimensions. The greedy procedure stops when at most the fraction
$`2/b^2` is missing. By the {bpref "few_normalized_translates"}[estimate for normalized translates],
restricting those same translates to the ramified source costs at most another $`2d_T/b^2`
dimensions, leaving rank at least $`(1-4/b^2)d_T` within the stated translate budget.
:::

In the {bpref "main_inequality"}[main inequality], select a basis of the combined span from
the union of the translated generators. {bpref "covolume_le_of_norm_sq_at_le"}[Hadamard's inequality] turns
their squared-norm bounds into the squared-covolume bound. The index estimate applies to the
same basis, and the rank supplied by Theorem B lets {bpref "long_forms"}[Theorem C] give the
lower bound on the combined covolume and index.
