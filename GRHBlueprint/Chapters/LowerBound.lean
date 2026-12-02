import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The determinant lower bound" =>
%%%
htmlSplit := .never
%%%

The lower bound in {bpref "long_forms"}[Theorem C] comes from the ratio of
{bpref "chain_determinant"}[chain determinants] at the trivial twist and a well-chosen twist.
Fix {bpref "admissible_data"}[admissible data]. The chain $`\Theta_\xi` goes from the target forms on
$`Y_0` to forms on $`Y_m`, and $`Z(\xi)` is its Gram determinant. An $`m`-fold twist $`\xi` has its first
$`m` powers ramified at every place of its twisting set $`Q`. The
{bpref "lift_determinant"}[single-lift determinants] $`Z_j(\xi^j)` come from lifts on the spaces of
good forms on $`W_j`, with values in the forms on $`V_j`. Equality of Hecke multiplicities gives
each of these source spaces the same dimension $`d_T` as the target forms on $`Y_0`.

The {bpref "chain_determinant_factorization"}[factorization of the chain ratio] separates the
single-lift ratios from the factors that couple different positions in the chain. Then
{bpref "regular_twists_exist"}[a local choice of twists] makes the single-lift and coupling factors
amenable to {bpref "height_le"}[height estimates].

# The determinant and the exchange identity

:::definition "chain_determinant" (parent := "determinant_bound") (lean := "New.Data.chainDeterminant") (leanDocstring := "New.Data.chainDeterminant") (uses := "admissible_data")
:::

:::definition "lift_determinant" (parent := "determinant_bound") (lean := "New.Data.liftDeterminant") (leanDocstring := "New.Data.liftDeterminant") (uses := "admissible_data")
:::

The factors coupling different positions come from pairs of paths through squares of lifts and
transposed lifts. The {bpref "exchange_identity"}[exchange of theta integrals] compares the paths
when the residue data on the two sides are matched.
For the transfer of periods, a path through these squares starts in the $`\widetilde{Y}`
grid and enters the $`Y` grid at their common diagonal.

{grh_figure "exchange"}

:::theorem "exchange_identity" (parent := "determinant_bound") (lean := "New.Exchange.exchange_identity") (leanDocstring := "New.Exchange.exchange_identity")
:::

:::proof "exchange_identity"
Lift the matched residue functions to locally constant data on the completions at the places of
the modulus. The exchange theorem for those data compares the integrals with one trivial splitting
character. Its scalar comes from the equal-rank theta ratio and the product of partial Hecke
$`L`-values. The product condition on the two prescribed splitting characters ensures that changing
from the trivial splitting character multiplies both integrals by the same function of the
determinant on $`U(W)`.
:::

:::lemma_ "exchange_square" (parent := "determinant_bound") (lean := "New.Exchange.one_square_identity_of_isEdgeFamily") (leanDocstring := "New.Exchange.one_square_identity_of_isEdgeFamily")
:::

:::proof "exchange_square" (uses := "exchange_identity")
Apply the {bpref "exchange_identity"}[exchange identity] on $`U_1 \oplus U_2`. The real vector is
the product of the two edge polynomials on the smaller intermediate space. Pair the compositions
with a form on $`U_2` and expand their kernels as finite sums over the matched data. The two
summed operators agree up to $`\kappa/c`. The determinant transformation on each path gives the
equivariance clauses of the square law.
:::

:::theorem "chain_gram" (parent := "determinant_bound") (lean := "New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct") (leanDocstring := "New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct") (uses := "admissible_data")
:::

:::proof "chain_gram" (uses := "exchange_square")
Arrange the lifts in a triangle whose nodes record consecutive blocks of the chain. Its arrows
add or remove one block. The {bpref "exchange_square"}[square law] supplies the commutation
scalars for the weighted arrows. Along the base, choose descents as adjoints and apply Rallis'
formula to the single lifts. Commuting the weighted arrows expresses the Gram form of the chain
as a product of the Rallis operators, with one scalar contributed by each pair of blocks.
Converting to the inner products at the chain's levels cancels the residue group orders. The
remaining factors are the common single-lift normalization $`c_Q^m` and the exchange scalar.
If the original scalar vanishes at the trivial twist, injectivity forces the target space to
have dimension zero and the operator identity is immediate.
:::

:::theorem "chain_determinant_factorization" (parent := "determinant_bound") (lean := "New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq") (leanDocstring := "New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq") (uses := "admissible_data, chain_determinant, lift_determinant")
:::

:::proof "chain_determinant_factorization" (uses := "chain_gram")
The chain and the single lifts are injective, so their Gram determinants are positive. Take the
determinant of the {bpref "chain_gram"}[chain Gram operator]. For each single lift, Rallis' formula
and equality of Hecke multiplicities give the same Rallis determinant on the good forms on $`W_j`
as on the target forms. Comparing the determinant formulas cancels those Rallis factors and the
common factor $`c_Q^m`. Dividing by the untwisted identity cancels the fixed normalization and
leaves the single-lift ratios, the pairwise exchange ratios and the power of the modulus norm.
:::

The ratio formula holds at each twist. To use it in a {bpref "height_le"}[height bound], choose a
twist at each pair $`\iota\mid\ell` of a rational prime and an isomorphism
$`\iota:\mathbb{C}\simeq\overline{\mathbb{Q}}_\ell`. A {bpref "regular_twist_family"}[regular family] works simultaneously for the $`m` single lifts and
the rank-one character lifts that give the main Hecke values.

# Choosing regular twists

:::definition "regular_twist_family" (parent := "determinant_bound") (lean := "New.Data.IsRegularFamily") (leanDocstring := "New.Data.IsRegularFamily") (uses := "admissible_data")
:::

At each pair $`\iota \mid \ell`, the chosen twist has modulus norm prime to $`\ell`. For a
ramified critical pair, consisting of a character and an evaluation point, fix the lift index
and a sign. As $`\iota` varies, the inverse ratios of partial Hecke $`L`-values at the corresponding
powers $`\xi_\iota^{\pm j}` form a family of height at most $`x_1`.
For each $`j` the logarithmic denominator bounds are indexed by the rational prime, apply at every
embedding over that prime and sum to at most the denominator budget. They control both the
orthogonal projection to the range of the $`j`-th lift on integral forms orthogonal to the false
lifts and the pairings of projected test forms on the lines of the main character lifts.

:::lemma_ "regular_twists_exist" (parent := "determinant_bound") (lean := "New.exists_isRegularFamily") (leanDocstring := "New.exists_isRegularFamily") (uses := "admissible_data, regular_twist_family")
:::

:::proof "regular_twists_exist" (uses := "height_of_local_bounds")
For each $`\iota`, take the finite families of Galois representations attached to the good Hecke
eigensystems for each lift and to the main character-lift pairs. The local twisting theorem chooses
one auxiliary modulus and character whose first $`m` powers give small Selmer groups for both
families and control the inverse ratios for the ramified pairs. The Selmer bounds give the two
projection bounds, with a term from the number of level classes of $`U(1)` in the rank-one bound.
The local bounds are uniform over the isomorphisms above each prime. Sum the projection bounds
over rational primes to obtain the denominator budget, and use the
{bpref "height_of_local_bounds"}[height estimate from local bounds] for the inverse ratios.
:::

:::lemma_ "one_lift_height" (parent := "determinant_bound") (lean := "New.Data.heightLe_liftDeterminant_ratio") (leanDocstring := "New.Data.heightLe_liftDeterminant_ratio") (uses := "height_le, admissible_data, direction_amount, lift_determinant, regular_twist_family")
:::

:::proof "one_lift_height" (uses := "height_of_local_bounds")
Compress the comparison operator at a twist to the range of its single lift. Write $`\Delta_\xi`
for the determinant of the compression at $`\xi^j`. The comparison identity expresses the
{bpref "lift_determinant"}[single-lift determinant ratio] $`Z_j(1)/Z_j(\xi^j)` as the product of
$`\Delta_\xi/\Delta_1` and the $`d_T`-th power of an inverse Hecke-value ratio. Here $`\Delta_1` is
nonzero and serves as the common clearing multiplier in the height estimate. At infinity the
squared-norm bound for the untwisted comparison operator after each field automorphism bounds
the absolute value of the corresponding image of $`\Delta_1`. At $`\iota`,
{bpref "regular_twist_family"}[regularity] supplies a projection denominator bound.
Clearing the projection makes the eigenvalues of the cleared compression integral. The cost
for $`\Delta_{\xi_\iota}` is then at most $`d_T r` times the prime's logarithmic denominator bound.
The common multiplier and the local bounds together give a height bound for
$`\Delta_{\xi_\iota}/\Delta_1`.

The inverse Hecke-value ratio is built from $`k/2` main pairs and $`5m` ramified pairs before
squaring. For each main pair, the {bpref "height_of_local_bounds"}[height estimate from local bounds]
handles the pairings of projected test forms. Write $`H=\mathrm{denominatorBudget}` and
$`C=fmb/k+3x^{34}`. Each main inverse ratio has height at most $`2H+2C+2x_1-\mathrm{directionAmount}`,
where {bpref "direction_amount"}[the direction amount] is size less divisibility in one direction.
Each ramified inverse ratio has height at most $`x_1`. Add these costs, including the squaring
and the $`d_T`-th power, and use the parameter inequalities.
:::

:::theorem "good_twist_lift_heights" (parent := "determinant_bound") (lean := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (leanDocstring := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (uses := "height_le, admissible_data, direction_amount, lift_determinant")
:::

:::proof "good_twist_lift_heights" (uses := "regular_twist_family, regular_twists_exist, one_lift_height")
Choose a {bpref "regular_twists_exist"}[family of twists] satisfying the
{bpref "regular_twist_family"}[regularity conditions]. Apply the
{bpref "one_lift_height"}[single-lift height estimate] for every $`j` and substitute the
denominator budget. The positive term in the bound becomes $`d_T f a (\log b)^4/m`.
:::

:::lemma_ "chain_determinant_inverse_height" (parent := "determinant_bound") (lean := "New.Data.heightLe_chainDeterminant_one_div") (leanDocstring := "New.Data.heightLe_chainDeterminant_one_div") (uses := "height_le, admissible_data, direction_amount, main_amount, chain_determinant, lift_determinant")
:::

:::proof "chain_determinant_inverse_height" (uses := "chain_determinant_factorization")
Invert the {bpref "chain_determinant_factorization"}[chain factorization]. The modulus norm is a
unit at the prime of each local choice, so its power contributes zero height.
There are at most $`m^2t` inverse Hecke-value ratios, each with height at most $`x_1`. Their total
cost is at most $`b` before raising to $`d_T`. Add the $`m` single-lift height bounds and use
$`m k\,\mathrm{directionAmount}=\mathrm{mainAmount}` for the
{bpref "main_amount"}[main contribution].
:::

The determinant ratio compares the lifts of a full basis. To apply the
{bpref "covolume_add_index_nonneg"}[twisted-lattice inequality] to a smaller independent family,
complete it with {bpref "auxiliary_forms_span"}[auxiliary forms]. The untwisted lift of each added
form has small conjugate norms, and a single scalar for each twist makes the lifted form integral
away from the twist's modulus.

# Completing the family

The one-lift bounds each subtract $`d_T k` times the direction amount. Summing over the
$`m` lifts contributes $`-d_T M` to the height upper bound for the inverse chain ratio.
Here $`M` is the main amount, which enters positively on the other side of the
product-formula comparison.

:::theorem "auxiliary_forms_span" (parent := "determinant_bound") (lean := "New.Data.exists_span_isAuxiliaryForm_eq_top") (leanDocstring := "New.Data.exists_span_isAuxiliaryForm_eq_top") (uses := "admissible_data")
:::

:::proof "auxiliary_forms_span" (uses := "good_projection_integral, good_projection_size, exchange_square")
Use the {bpref "exchange_square"}[exchange square] in transferring periods across the $`m^2` turns
from the first path of the two grids to the last, as shown in the
[exchange figure](The-determinant-lower-bound/#grh-figure-exchange). The resulting scalar
has one factor for each turn. The last-path period bounds give a spanning family of principal-level forms with integral
scaled lifts and small untwisted lifts. Normalize the scalar by its value at the trivial twist
and project the spanning family onto the target forms. The projection preserves integrality by
the {bpref "good_projection_integral"}[integrality estimate]. The
{bpref "good_projection_size"}[squared-norm estimate] bounds the logarithmic cost of the projection
by $`x^{99}`, which the parameter inequalities absorb.
:::

:::theorem "long_forms_completion_cost" (parent := "determinant_bound") (lean := "New.Data.integral_forms_long_with_completion_cost") (leanDocstring := "New.Data.integral_forms_long_with_completion_cost") (uses := "index_le, covolume_le, admissible_data, target_lattice, main_amount")
:::

:::proof "long_forms_completion_cost" (uses := "height_le, norm_sq_at, twisted_lattice_volume, covolume_add_index_nonneg, direction_amount, lift_determinant, good_twist_lift_heights, chain_determinant_inverse_height, auxiliary_forms_span")
Choose the {bpref "good_twist_lift_heights"}[local family with single-lift height bounds] and use
the {bpref "chain_determinant_inverse_height"}[chain ratio height estimate]. Complete the given
independent family with $`d_T-n` forms from the {bpref "auxiliary_forms_span"}[auxiliary family]. The {bpref "norm_sq_at"}[conjugate squared norms] of each added form's untwisted lift cost
at most $`2x_1^2b^2` in logarithmic scale. The inverse squared modulus of the clearing scalar has
{bpref "height_le"}[height] at most $`b` by the small ratios bound applied to the turn factors.
The {bpref "twisted_lattice_volume"}[volume of the target lattice] at each twist is the chain
determinant and is positive by injectivity. Apply the
{bpref "covolume_add_index_nonneg"}[product-formula inequality] with the chain ratio height and
the two costs per added form.
:::
