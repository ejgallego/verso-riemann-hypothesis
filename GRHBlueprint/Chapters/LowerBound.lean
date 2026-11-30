import Verso
import VersoManual
import VersoBlueprint
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The determinant lower bound" =>
%%%
htmlSplit := .never
%%%

The comparison in Theorem C uses the chain of theta lifts $`\Theta_\xi` from $`Y_0` to $`Y_m`,
restricted to the target forms on $`Y_0`. An $`m`-fold twist $`\xi` has its first $`m` powers ramified at
every place of its twisting set $`Q`. Write $`Z(\xi)` for the Gram determinant of $`\Theta_\xi` and
$`Z_j(\xi^j)` for that of the lift from the good forms on $`W_j` to the forms on $`V_j` at $`\xi^j`.
The target dimension is $`d_T`. The good forms on each $`W_j` have the same dimension, by equality
of Hecke multiplicities with the target forms.

# The determinant and the exchange identity

:::definition "chain_determinant" (lean := "New.Data.chainDeterminant") (leanDocstring := "New.Data.chainDeterminant") (uses := "admissible_data")
:::

:::definition "lift_determinant" (lean := "New.Data.liftDeterminant") (leanDocstring := "New.Data.liftDeterminant") (uses := "admissible_data")
:::

To calculate the norm of the chain, arrange lifts and transposed lifts around squares. The two
paths through a square are compared by exchanging theta integrals with matched residue data.

:::theorem "exchange_identity" (lean := "New.Exchange.exchange_identity") (leanDocstring := "New.Exchange.exchange_identity")
:::

:::proof "exchange_identity"
Lift the matched residue functions to locally constant data on the completions at the places of
the modulus. The exchange theorem for those data compares the integrals with one trivial splitting
character. Its scalar comes from the equal-rank theta ratio and the product of partial Hecke
$`L`-values. The product condition on the two prescribed splitting characters ensures that changing
from the trivial splitting character multiplies both integrals by the same function of the
determinant on $`U(W)`.
:::

:::lemma_ "exchange_square" (lean := "New.Exchange.one_square_identity_of_isEdgeFamily") (leanDocstring := "New.Exchange.one_square_identity_of_isEdgeFamily")
:::

:::proof "exchange_square" (uses := "exchange_identity")
Use the exchange identity on $`U_1 \oplus U_2`, with the real vector given by the product of the
two edge polynomials on the smaller intermediate space. Pair the compositions with a form on
$`U_2` and expand their kernels as finite sums over the matched data. This yields the equality of
the two summed operators up to $`\kappa/c`. The determinant transformation on each path gives the
equivariance clauses of the square law.
:::

:::theorem "chain_gram" (lean := "New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct") (leanDocstring := "New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct") (uses := "admissible_data")
:::

:::proof "chain_gram" (uses := "exchange_square")
Build a triangle whose nodes record consecutive blocks of the chain and whose arrows add or
remove one block. The square law gives commutation scalars for the weighted arrows. Along the
base of the triangle, choose the descents as adjoints and apply Rallis' formula to the single lifts.
Commuting the weighted arrows expresses the Gram form of the chain as a product of the Rallis
operators, with one scalar contributed by each pair of blocks. Converting to the inner products at
the chain's levels cancels the residue group orders. The remaining factors are the common
single-lift normalization $`c_Q^m` and the scalar whose absolute value is given above.
If the original scalar vanishes at the trivial twist, injectivity forces the target space to
have dimension zero and the operator identity is immediate.
:::

:::theorem "chain_determinant_factorization" (lean := "New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq") (leanDocstring := "New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq") (uses := "admissible_data, chain_determinant, lift_determinant")
:::

:::proof "chain_determinant_factorization" (uses := "chain_gram")
The chain and the single lifts are injective, so their Gram determinants are positive. Take the
determinant of the chain Gram operator. For each single lift, Rallis' formula and equality of
Hecke multiplicities give the same Rallis determinant on the good forms on $`W_j` as on the
target forms. Comparing the determinant formulas cancels those Rallis factors and the common
factor $`c_Q^m` in the Gram operators. Dividing by the untwisted identity cancels the fixed
normalization and leaves the single-lift ratios, the pairwise exchange ratios and the power
of the modulus norm.
:::

To estimate the inverse determinant ratios, choose a twist at each pair
$`\iota \mid \ell` of a rational prime and an isomorphism
$`\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell`. The same local choice must work for all
$`m` single lifts and for the rank-one character lifts that give the main Hecke values.

# Choosing regular twists

:::definition "regular_twist_family" (lean := "New.Data.IsRegularFamily") (leanDocstring := "New.Data.IsRegularFamily") (uses := "admissible_data")
:::

The modulus norm of the chosen twist is prime to $`\ell`. For every ramified pair, the inverse
ratios of partial Hecke $`L`-values at powers $`\xi_\iota^{\pm j}` have height at most $`x_1`.
For each $`j` the logarithmic denominator bounds are indexed by the rational prime, apply at every
embedding over that prime and sum to at most the denominator budget. They control both the
orthogonal projection to the range of the $`j`-th lift on integral forms orthogonal to the false
lifts and the pairings of projected test forms on the lines of the main character lifts.

:::lemma_ "regular_twists_exist" (lean := "New.exists_isRegularFamily") (leanDocstring := "New.exists_isRegularFamily") (uses := "admissible_data, regular_twist_family")
:::

:::proof "regular_twists_exist" (uses := "height_of_local_bounds")
For each $`\iota`, take the finite families of Galois representations attached to the good Hecke
eigensystems for each lift and to the main character-lift pairs. The local twisting theorem chooses
one auxiliary modulus and character whose first $`m` powers give small Selmer groups for both
families and control the inverse ratios for the ramified pairs. The Selmer bounds give the two
projection bounds, with a term from the number of level classes of $`U(1)` in the rank-one
bound. The local bounds are uniform over the isomorphisms above each prime. Summing them over
rational primes gives the height and denominator budgets for the chosen family.
:::

:::lemma_ "one_lift_height" (lean := "New.Data.heightLe_liftDeterminant_ratio") (leanDocstring := "New.Data.heightLe_liftDeterminant_ratio") (uses := "height_le, admissible_data, direction_amount, lift_determinant, regular_twist_family")
:::

:::proof "one_lift_height" (uses := "height_of_local_bounds")
Compress the comparison operator at a twist to the range of its single lift and write $`\Delta_\xi`
for the determinant of that compression at $`\xi^j`. The comparison identity makes
$`Z_j(1)/Z_j(\xi^j)` the product of $`\Delta_\xi/\Delta_1` and the $`d_T`-th power of an inverse
Hecke-value ratio. Here $`\Delta_1` is nonzero and serves as the common height multiplier. At
infinity the conjugate norms of the untwisted comparison operator bound the conjugates of
$`\Delta_1`. At $`\iota`, clearing the projection makes the eigenvalues of the cleared compression
integral, so the bound for $`\Delta_{\xi_\iota}` costs at most $`d_T r` times the prime's logarithmic
denominator bound. The Hecke-value ratio is built from $`k/2` main pairs and $`5m` ramified
pairs before squaring. Each main inverse ratio contributes at most
$`6\,\mathrm{denominatorBudget} - \mathrm{directionAmount}` and each ramified inverse ratio
contributes at most $`x_1`. Combining the height bounds gives the stated cost by the parameter
inequalities.
:::

:::theorem "good_twist_lift_heights" (lean := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (leanDocstring := "New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div") (uses := "height_le, admissible_data, direction_amount, lift_determinant")
:::

:::proof "good_twist_lift_heights" (uses := "regular_twist_family, regular_twists_exist, one_lift_height")
Choose a regular family and apply the single-lift height bound for every $`j`.
Substitute the denominator budget to write the positive term in the bound as
$`d_T f a (\log b)^4/m`.
:::

:::lemma_ "chain_determinant_inverse_height" (lean := "New.Data.heightLe_chainDeterminant_one_div") (leanDocstring := "New.Data.heightLe_chainDeterminant_one_div") (uses := "height_le, admissible_data, direction_amount, main_amount, chain_determinant, lift_determinant")
:::

:::proof "chain_determinant_inverse_height" (uses := "chain_determinant_factorization")
Invert the factorization. The modulus norm is a unit at the corresponding prime, so its power
contributes zero height. The at most $`m^2t` inverse Hecke-value ratios each cost at most $`x_1`, for
a total of at most $`b` before raising to $`d_T`. Add the $`m` single-lift height bounds and use
$`m k\,\mathrm{directionAmount} = \mathrm{mainAmount}`.
:::

The last input to the covolume comparison is a supply of vectors that can complete any
independent family to a basis. For these vectors, the untwisted lift has small conjugate norms and
a single scalar for each twist makes the lifted form integral away from its modulus.

# Completing the family

:::theorem "auxiliary_forms_span" (lean := "New.Data.exists_span_isAuxiliaryForm_eq_top") (leanDocstring := "New.Data.exists_span_isAuxiliaryForm_eq_top") (uses := "admissible_data")
:::

:::proof "auxiliary_forms_span" (uses := "good_projection_integral, good_projection_size, exchange_square")
Transfer periods along the $`m^2` turns taking the first path of the two grids to the last.
The resulting scalar has one factor for each turn. The last-path period bounds give a spanning
family of principal-level forms with integral scaled lifts and small untwisted lifts. Normalize
the scalar by its value at the trivial twist and project the spanning family onto the target
forms. This projection preserves the required integrality and adds at most $`x^{99}` to the
logarithmic squared-norm bound, which the parameter inequalities absorb.
:::

:::theorem "long_forms_completion_cost" (lean := "New.Data.integral_forms_long_with_completion_cost") (leanDocstring := "New.Data.integral_forms_long_with_completion_cost") (uses := "index_le, covolume_le, admissible_data, target_lattice, main_amount")
:::

:::proof "long_forms_completion_cost" (uses := "height_le, norm_sq_at, twisted_lattice_volume, covolume_add_index_nonneg, direction_amount, lift_determinant, good_twist_lift_heights, chain_determinant_inverse_height, auxiliary_forms_span")
Choose the local family with the single-lift height bounds, and complete the given independent
family with $`d_T-n` auxiliary forms. The untwisted squared norm of each added form costs at most
$`2x_1^2b^2` in logarithmic scale. The inverse squared modulus of the clearing scalar has height
at most $`b` by the small ratios bound applied to the turn factors. The chain determinant is the
volume of the target twisted lattice and is positive by injectivity. Apply the product-formula
inequality for twisted lattices with the resulting chain ratio height and the two costs per added
form.
:::
