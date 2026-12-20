import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Spanning and the second moment" =>
%%%
htmlSplit := .never
%%%

{bpref "enough_forms"}[Theorem B] finds a small set of translates of the source image that
spans almost all of the target. Each additional translate has a cost in the
{bpref "short_index"}[index bound of Theorem A(b)]. The second moment controls how many
translates the spanning argument needs.

For {bpref "admissible_data"}[admissible data] $`D`, the Poincaré map $`\mathcal P` sends all
source forms on $`X_0` to forms of principal level on $`Y_0`. The finite group $`\bar G` of
chosen residue linear groups acts unitarily on those forms. The central idempotent $`e_0`
projects onto the good forms, the target of dimension $`d_T`. For the second moment, write
$`L` for the Poincaré map in Euclidean source coordinates, rescaled by
$`(\operatorname{vol}(J)\nu)^{-1/2}`, where $`J` is the principal-level subgroup associated to
$`p_0p_1` and $`\nu` is the unipotent covolume. Write $`D_X` for the dimension of all source forms and
$`\|\cdot\|_{\mathrm{HS}}` for the Hilbert–Schmidt norm.

# Unfolding and the second moment

A {bpref "filling"}[filling] packages the data for unfolding the Poincaré inner products.
The {bpref "filling_data"}[filling for these spaces] turns the second moment into sums of
amplitudes indexed by source coordinates and finite translates.

:::definition "filling" (lean := "New.Filling") (leanDocstring := "New.Filling") (parent := "second_moment")
:::

:::definition "filling_data" (lean := "New.Data.filling") (leanDocstring := "New.Data.filling") (uses := "admissible_data, filling") (parent := "second_moment")
:::

The source coordinates pair a double coset of the definite group on $`X_0` at its source level
with a coordinate of the product of the Bessel systems. With the standard inner product in these
coordinates, the squared Hilbert–Schmidt norm of $`L^*sL` is the sum of the squared norms of its
blocks.

:::theorem "poincare_amplitude_blocks" (lean := "New.Data.hasAmplitudeBlocks_scaledPoincare") (leanDocstring := "New.Data.hasAmplitudeBlocks_scaledPoincare") (uses := "admissible_data, filling_data") (parent := "second_moment")
:::

:::proof "poincare_amplitude_blocks"
In the source coordinates, the unscaled map agrees with the Poincaré series for the
{bpref "filling_data"}[filling fitted to $`Y_0`]. The Petersson unfolding computes the inner
products of the basis images as $`\operatorname{vol}(J)` times the sums of amplitudes. Both copies of the map in each inner
product contribute the scale factor, so the resulting coefficient of the amplitude sum is
$`\nu^{-1}`.
:::

:::theorem "filling_second_moment" (lean := "New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le") (leanDocstring := "New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le") (uses := "filling") (parent := "second_moment")
:::

:::proof "filling_second_moment"
Summing the squared block norms identifies $`\|L^*sL\|_{\mathrm{HS}}^2` with the unfolded second
moment at $`s`. The inner products of the translates of $`LL^*` make this function of positive type.
At the identity, the estimate $`\|L^*L-1\|_{\mathrm{HS}}^2\le b^{-12}D_X` gives
$`\|L^*L\|_{\mathrm{HS}}^2\le 2D_X` by the triangle inequality.

The bound for unfolded moments takes the subgroup fixing vectors at chosen places above $`p_0`
that maximizes the sum over the subgroup weighted by $`b^{6k}` per fixed place, where $`k` is the
rank of $`X_0`. If all places are fixed, positive type bounds each term by the value at the
identity. Counting the scalar cosets and estimating the remaining link sums then bounds the
weighted sum. Otherwise, maximality bounds the sums over subgroups fixing one more vector. The
bounds for non-open reductions then give at most $`b^{-4}` of the sum over the maximizing subgroup.
The open-cell estimate bounds the open contribution, and absorbing the non-open part yields the
factor $`1+9b^{-4}`. The empty set of fixed places gives the full group sum.
:::

:::theorem "scaled_poincare_second_moment" (lean := "New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le") (leanDocstring := "New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le") (uses := "admissible_data, filling_data") (parent := "second_moment")
:::

:::proof "scaled_poincare_second_moment" (uses := "poincare_amplitude_blocks, filling_second_moment")
Use the {bpref "poincare_amplitude_blocks"}[amplitude blocks] to apply the
{bpref "filling_second_moment"}[unfolded second-moment bound] to the unitary level action.
The index of the sum in the filling data groups the chosen places by the prime below them.
Reindex by the bijection with $`\bar G`, which lists all chosen places together.
:::

:::theorem "spanning_target_dimension" (lean := "New.Data.targetDim_le_card_mul_besselDegree_mul_mass") (leanDocstring := "New.Data.targetDim_le_card_mul_besselDegree_mul_mass") (uses := "admissible_data, filling_data") (parent := "second_moment")
:::

:::proof "spanning_target_dimension"
Transfer the dimension of the good forms to the definite space $`W_m` by equality of
multiplicities. There the good forms lie in the principal-level forms, whose dimension is the
number of classes times the dimension of the weight representation. At this free level the
number of classes is $`\#\bar G` times the standard lattice mass $`\mathrm{mass}_r`. Weyl's
dimension formula identifies the dimension of the weight representation with the product
$`\deg` of the Bessel formal degrees.
:::

:::lemma_ "target_weighted_second_moment" (lean := "New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le") (leanDocstring := "New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le") (uses := "admissible_data, filling_data") (parent := "second_moment")
:::

:::proof "target_weighted_second_moment" (uses := "scaled_poincare_second_moment, spanning_target_dimension")
The same factor $`\deg\,\mathrm{mass}_r` appears in both estimates.
Here $`\deg` is the product of the Bessel formal degrees over the infinite places, and
$`\mathrm{mass}_r` is the weighted count of classes in the genus of the standard rank-$`r`
lattice, with weights reciprocal to the orders of their stabilizers. The
{bpref "spanning_target_dimension"}[bound for $`d_T`] is $`|\bar G|\deg\,\mathrm{mass}_r`, and
the {bpref "scaled_poincare_second_moment"}[bound for the second moment] is
$`(1+9b^{-4})D_X^2/(\deg\,\mathrm{mass}_r)`. Multiplying cancels the common factor and
leaves $`|\bar G|(1+9b^{-4})D_X^2`.
:::

# From the moment bounds to few translates

The {bpref "target_weighted_second_moment"}[target-weighted second moment] controls the average
size of projected translates. The {bpref "good_poincare_near_isometry"}[near-isometry]
converts a size estimate for a projected map into a bound for the dimension of its preimage.
For each target subspace, they give a translate under which its preimage has dimension at most
a certain fraction of the source dimension. That fraction depends on the subspace’s share of
the target and the error.

{grh_figure "spanning"}

:::theorem "good_poincare_near_isometry" (lean := "New.Data.isNearIsometry_e₀_comp_scaledPoincare") (leanDocstring := "New.Data.isNearIsometry_e₀_comp_scaledPoincare") (uses := "admissible_data, filling_data") (parent := "second_moment")
:::

:::proof "good_poincare_near_isometry" (uses := "poincare_amplitude_blocks")
Use the tensor product of the central idempotents at $`p_0` and $`p_1` to write the projector
$`e_0`. For each prime the real part of the complementary idempotent's coefficient at the
identity is at most $`b^{-8}/2`. The
{bpref "poincare_amplitude_blocks"}[translated amplitude estimates] give
$`\|(1-e_0)L\|_{\mathrm{HS}}^2\le 4b^{-4}D_X`. The identity estimate gives a mean-square lower
bound for $`L` with error $`b^{-4}D_X`. Subtracting the squared norm lost under orthogonal
projection gives the claimed error $`5b^{-4}D_X`.
:::

:::theorem "good_poincare_spread" (lean := "New.Data.isSpread_goodPoincare") (leanDocstring := "New.Data.isSpread_goodPoincare") (uses := "admissible_data") (parent := "second_moment")
For admissible data, let $`\bar G` be the chosen finite group and $`\mathcal P`
the unscaled Poincaré map from the full source space to forms on $`Y_0`.
For $`s\in\bar G`, form $`B_s` by applying $`\mathcal P`, translating by $`s`,
projecting onto the good forms in the target and multiplying by $`|\bar G|`.
Let $`D_X` be the dimension of the full source, $`d_T` the dimension of the
target and $`b` the weight at the $`b`-places. All dimensions are over $`\mathbb C`.

For every target subspace $`F`, write $`\alpha=\dim F/d_T`. There is an element
$`s\in\bar G` for which
$$`\dim B_s^{-1}(F)\le\left(\frac{1+\alpha}{2}+\frac{3}{16b^2}\right)D_X.`
:::

:::proof "good_poincare_spread" (uses := "filling_data, target_weighted_second_moment, good_poincare_near_isometry")
Centrality makes $`e_0` commute with the unitary action. The size of $`b` lets us use the common
error $`\varepsilon_0=(8b^2)^{-1}` in both hypotheses of the spreading theorem. The
{bpref "target_weighted_second_moment"}[second-moment bound] controls the average squared norm
of the translates projected onto a target subspace $`F`. Choose a translate with squared
norm at most this average. For the preimage $`U` of $`F` under $`e_0sL`, this norm bounds
$`\|e_0L\operatorname{pr}_U\|_{\mathrm{HS}}^2` by unitarity and commutation. The
{bpref "good_poincare_near_isometry"}[near-isometry bound] then controls the dimension of $`U`.
The linear change of source coordinates and the nonzero scalar factors preserve the preimage
dimensions when passing to $`\#\bar G\,e_0s\mathcal P`.
:::

:::lemma_ "spanning_target_positive" (lean := "New.Data.targetDim_pos") (uses := "admissible_data") (parent := "second_moment")
The target dimension $`d_T` is positive.
:::

:::proof "spanning_target_positive" (uses := "good_poincare_near_isometry")
The map $`e_0L` is the scaled Poincaré map followed by projection onto the good forms.
On the whole source, the {bpref "good_poincare_near_isometry"}[mean-square lower bound] gives
$`\|e_0L\|_{\mathrm{HS}}^2\ge(1-5b^{-4})D_X>0` because the source is nonzero and
$`5b^{-4}<1`. Thus the image contains a nonzero good form.
:::

:::theorem "few_normalized_translates" (lean := "New.Data.exists_le_finrank_iSup_range_normalizedPoincare") (leanDocstring := "New.Data.exists_le_finrank_iSup_range_normalizedPoincare") (uses := "admissible_data, ramified_source_forms") (parent := "second_moment")
:::

:::proof "few_normalized_translates" (uses := "filling_data, good_poincare_spread")
Apply the {bpref "good_poincare_spread"}[spreading bound] to the full source. If
the current span $`F` fills a fraction $`\alpha` of the target, some translate has preimage
of $`F` of dimension at most $`((1+\alpha)/2+3\varepsilon_0/2)D_X`, with
$`\varepsilon_0=(8b^2)^{-1}`. This preimage is the kernel of the map to the quotient by $`F`.
By rank–nullity the translate therefore fills at least
$`((1-\alpha)/2-3\varepsilon_0/2)D_X` new dimensions. While $`1-\alpha>16\varepsilon_0`,
this gain is at least $`(2/5)(1-\alpha)D_X`.

The {bpref "spanning_target_positive"}[target has positive dimension], and so does the full
source. Above the stopping threshold, each greedy step shrinks the remaining codimension
by a factor at most $`1-\gamma\le e^{-\gamma}`, where $`\gamma=2D_X/(5d_T)`.
At the start the span is zero and $`16\varepsilon_0<1`, so the first gain is at least
$`\gamma d_T`. It is also at most $`d_T`, hence $`\gamma\le1`. After at most
$`\lceil\log(b^2/2)/\gamma\rceil` steps the missing fraction is
at most $`16\varepsilon_0=2/b^2`. Let $`t` be the set of translates chosen. Rounding the step count up gives
$$`\begin{aligned}
\#t\,D_X &\le \tfrac{5}{2}\bigl(1+\log(b^2/2)\bigr)d_T \\
         &\le 5d_T\log(1+2b^2).
\end{aligned}`

Let $`N` be the level prime and $`f` the number of infinite places of $`E`. The
{bpref "ramified_source_forms"}[ramified source] has codimension at most
$`fD_X/(N-1)\le b^{-8}D_X`, so the images of a complementary subspace account for at most
$`\#t\,b^{-8}D_X\le 2d_T/b^2` further dimensions. The normalized maps have the same images as the restricted translates,
since the normalization multiplies each map by a nonzero scalar. The two losses add to at most
$`4d_T/b^2`, and $`\dim_{\mathbb C}\mathrm{src}\le D_X` gives the claimed budget for the
ramified source.
:::

{grh_figure "greedy-translates"}

The {bpref "spanning_target_positive"}[positive target dimension] and the estimate on
{bpref "few_normalized_translates"}[normalized translates] give {bpref "enough_forms"}[Theorem B].
In the {bpref "main_inequality"}[main inequality], the translate count controls the total
index cost, and the rank bound gives the size of the family to which
{bpref "long_forms"}[Theorem C] applies.
