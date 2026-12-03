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
Integrating the two theta kernels over $`[U(V)]` and $`[U(V')]` gives two functions of the same
point in $`U(W)`, where the ranks of $`V` and $`V'` add up to that of $`W`. Lift the matched
residue data to the completions at the places of the modulus. The comparison starts on standard
determinant data in a larger space and descends by taking constant terms along hyperbolic planes.
Equivariance then extends it to all matched data. For the cuspidal tower property, see
[Chenyan Wu, Proposition 3.1](https://arxiv.org/abs/1409.0770).

For these character integrals, the isotropic-line terms give Tate zeta integrals. At step $`z`
the finite factors give $`|L^S(z,\nu)|N_S^{z-1/2}` up to fixed normalization, where $`N_S` is the
product of residue-field sizes at the places $`S` of the modulus. The partial $`L`-function omits
the Euler factors at $`S` and their conjugates. The normalized equal-rank squared period is a
fixed nonzero constant for a suitable Schwartz vector. With
$`e=(\operatorname{rk} V-\operatorname{rk} V')/2`, the remaining factors give
$`|c|^2=C N_S^{e^2}\prod_{z=1}^e |L^S(z,\nu)|^2`, since
$`\sum_{z=1}^e(2z-1)=e^2`.

The comparison first uses a trivial splitting character on the $`V` side. When the character
on that side is changed to $`\alpha`, the product condition on the two prescribed characters
makes both integrals acquire the same factor $`\alpha(\det g)^{-1}`.
:::

:::lemma_ "exchange_square" (parent := "determinant_bound") (lean := "New.Exchange.one_square_identity_of_isEdgeFamily") (leanDocstring := "New.Exchange.one_square_identity_of_isEdgeFamily")
:::

:::proof "exchange_square" (uses := "exchange_identity")
The square compares lifting from $`U_1` up and then taking a transposed lift down to $`U_2` with
taking the transposed lift first through the smaller intermediate space. The edge polynomials
specify each arrow's real Fock vector, the test vector at the archimedean places in the
theta kernel. Their product in the two row blocks on the
smaller space gives the real datum for the {bpref "exchange_identity"}[exchange identity] on
$`U_1\oplus U_2`, which supplies a real Schwartz vector for the larger side.

Pair the two compositions with a test form on $`U_2` and expand the residue data in matrix
indicators.
The smaller-side theta integral gives the pairing directly. On the larger side, factor polynomial
data into the two column blocks and use real convolution on each edge. Continuity extends the
comparison to the real Schwartz vector given by exchange. This yields a scalar $`\kappa`,
possibly zero and common to the family, multiplying the up-then-down pairing. After summing
against the matched residue functions and dividing by $`c\ne0`, the down-then-up sum is
$`\kappa/c` times the up-then-down sum. A change of basis scales each path by the residue
character of its determinant, giving the square law's equivariance.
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
handles the pairings of projected test forms. Write $`B=f a(\log b)^3/(mk)` for the denominator
budget and set $`C=fmb/k+3x^{34}`. Each main inverse ratio has height at most $`2B+2C+2x_1-h`,
where $`h` is the {bpref "direction_amount"}[direction amount], the size less divisibility in one
direction. Each ramified inverse ratio has height at most $`x_1`. Add these costs, including the
squaring and the $`d_T`-th power, and use the parameter inequalities.
:::

:::theorem "good_twist_lift_heights" (parent := "determinant_bound") (lean := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (leanDocstring := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (uses := "height_le, admissible_data, direction_amount, lift_determinant")
:::

:::proof "good_twist_lift_heights" (uses := "regular_twist_family, regular_twists_exist, one_lift_height")
One {bpref "regular_twists_exist"}[family of twists] works for all lift indices. Its
{bpref "regular_twist_family"}[regularity] supplies small ratios and bounds the total logarithmic
denominator loss for each lift by $`B=f a(\log b)^3/(mk)`. The
{bpref "one_lift_height"}[single-lift height estimate] gives
$`d_T k((\log b)B-h)`, with $`h` the direction amount. The extra factor $`\log b` raises the
third power in the budget to a fourth power. Multiplying by $`k` cancels the $`k` in the
denominator, leaving $`d_T(f a(\log b)^4/m-kh)` per lift.
:::

:::lemma_ "chain_determinant_inverse_height" (parent := "determinant_bound") (lean := "New.Data.heightLe_chainDeterminant_one_div") (leanDocstring := "New.Data.heightLe_chainDeterminant_one_div") (uses := "height_le, admissible_data, direction_amount, main_amount, chain_determinant, lift_determinant")
:::

:::proof "chain_determinant_inverse_height" (uses := "chain_determinant_factorization")
Inverting the {bpref "chain_determinant_factorization"}[chain factorization] separates
$`Z(1)/Z(\xi_\iota)` into the single-lift ratios and the inverse coupling scalar raised to
$`d_T`. The scalar contains a rational power of the twist modulus norm. That norm is an
$`\ell`-adic unit at the prime of each $`\iota`, so the power adds no height.

For each pair $`1\le i<j\le m`, the coupling factor compares Hecke values for the quotient of
the untwisted lift characters at $`\xi_\iota^{j-i}` and at the trivial twist. It has $`t=5r`
ratios, each of whose inverses has height at most $`x_1`. Thus the inverse scalar costs at most
$`m^2t x_1\le b` before raising to $`d_T`. The $`m` single-lift bounds add to
$`d_T(f a(\log b)^4-M)`, with $`M=mkh` the {bpref "main_amount"}[main contribution].
Adding the two costs gives $`d_T(b+f a(\log b)^4-M)`.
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
