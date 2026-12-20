import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main
import New.Reduction.Lattices.Colength
import New.Reduction.Lattices.Heights

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Colength and heights" =>
%%%
htmlSplit := .never
%%%

{bpref "colength_dvd"}[Colength bounds] control the determinant cost of using a matrix to carry a
family into an integral module. They give a
{bpref "index_le_of_colength"}[criterion for the index of a twisted lattice].
{bpref "height_le"}[Heights] combine local bounds over all primes with a single archimedean
bound, which is how the {bpref "height_volume_div"}[twisted Gram determinants are compared].

# Local colength

An endomorphism is {bpref "onto_up_to_colength"}[onto up to colength] when it preserves the
module and its image modulo a prime power has bounded colength. The
{bpref "onto_up_to_colength_prod"}[product bound] applies to the
{bpref "marked_hecke_product_colength"}[product of marked Hecke operators] in the upper bound.

In the colength lemmas below, $`M\multimap_z N` denotes the
{bpref "colength_dvd"}[finite-family determinant condition] with bound $`z`.
The matrix acts on the entire finite family, so one determinant measures the cost of all
the row combinations at once. Successive changes of family multiply the determinants, which
is why estimates for individual Hecke operators give an estimate for their product.

:::definition "colength_dvd" (lean := "New.ColengthDvd") (leanDocstring := "New.ColengthDvd") (parent := "lattices_and_heights")
:::

:::lemma_ "colength_trans" (lean := "Submodule.ColengthDvd.trans") (leanDocstring := "Submodule.ColengthDvd.trans") (parent := "lattices_and_heights")
:::

:::proof "colength_trans"
Choose a matrix taking the given family into the intermediate module and a second matrix taking
the resulting family into the final module. The product matrix acts by the two successive
changes of family, and its determinant divides the product of the bounds.
:::

{grh_figure "colength-family"}

:::lemma_ "colength_comp" (lean := "Submodule.ColengthDvd.map_sup_smul") (leanDocstring := "Submodule.ColengthDvd.map_sup_smul") (parent := "lattices_and_heights")
:::

:::proof "colength_comp" (uses := "colength_trans")
Push the second colength bound forward by the endomorphism. The modulus submodule maps into
itself because the endomorphism preserves $`M`. The first bound carries the family into the sum of
the endomorphism's image and that modulus submodule. Apply the pushed-forward bound there and
use {bpref "colength_trans"}[multiplicativity along the two changes of family].
:::

:::definition "onto_up_to_colength" (lean := "New.IsOntoUpToColength") (leanDocstring := "New.IsOntoUpToColength") (uses := "colength_dvd") (parent := "lattices_and_heights")
:::

:::lemma_ "onto_up_to_colength_prod" (lean := "New.IsOntoUpToColength.prod") (leanDocstring := "New.IsOntoUpToColength.prod") (uses := "onto_up_to_colength") (parent := "lattices_and_heights")
:::

:::proof "onto_up_to_colength_prod" (uses := "colength_dvd, colength_comp")
Induct over the list of endomorphisms. The identity has loss zero. At each step the composite preserves the module. The
{bpref "colength_comp"}[composition bound] multiplies the determinant divisibility bounds,
so their exponents add.
:::

:::lemma_ "colength_of_det" (lean := "New.ColengthDvd.of_det_dvd") (leanDocstring := "New.ColengthDvd.of_det_dvd") (uses := "colength_dvd") (parent := "lattices_and_heights")
Let $`O` be a commutative ring with total divisibility, so for any two
elements of $`O` one divides the other. Let $`A` be a square matrix indexed
by a finite set $`I`. Suppose $`\det A\mid z` in $`O` and the image of $`A`
acting on column vectors lies in an $`O`-submodule $`L` of $`O^I`.
Then $`L` has colength dividing $`z` in $`O^I`.

This means that for every finite family $`v_1,\ldots,v_n` in $`O^I`
there is an $`n\times n` matrix $`B` over $`O` with $`\det B\mid z` such
that for every $`1\le i\le n`,
$$`\sum_{j=1}^n B_{ij}v_j\in L.`
:::

:::proof "colength_of_det" (uses := "colength_trans")
Put the matrix into Smith normal form over a ring with total divisibility. In the resulting coordinates,
membership in its image is divisibility by one diagonal entry in each coordinate. For a single
coordinate, choose a vector in the finite family whose value at that coordinate divides all
the other values. Subtract suitable multiples of it to clear that coordinate in the other
vectors, and multiply the chosen vector by the required divisor. The resulting row operation
has determinant that divisor. Impose the conditions successively and
{bpref "colength_trans"}[multiply the determinant bounds].
The product of the diagonal entries divides the stated bound because it agrees with the original
determinant up to a unit.
:::

# Heights of families

Each index pair joins a prime $`\ell` to a ring isomorphism
$`\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell`. The family may vary with the pair.
The clearing scalar is shared, so the archimedean contribution is paid once.
Multiplying two families multiplies their clearing scalars and adds the bounds. For the
{bpref "height_scaled_gram"}[scaled Gram determinant], a bound at the finite places suffices.
The {bpref "height_nonneg_one"}[height of the constant family with value one] then gives the sign in the
{bpref "covolume_add_index_nonneg"}[covolume and index inequality].

:::definition "height_le" (lean := "TauCeti.PrimePadicIso.HeightLe") (leanDocstring := "TauCeti.PrimePadicIso.HeightLe") (parent := "lattices_and_heights")
:::

:::lemma_ "height_of_local_bounds" (lean := "TauCeti.PrimePadicIso.HeightLe.of_le") (leanDocstring := "TauCeti.PrimePadicIso.HeightLe.of_le") (uses := "height_le") (parent := "lattices_and_heights")
:::

:::proof "height_of_local_bounds"
Apply the height bound from local logarithmic estimates with clearing scalar $`H=1` and
archimedean cost zero. That result replaces negative local contributions by zero. Every sum of
the resulting costs is a sum of the original costs over the subset where they are nonnegative.
:::

:::lemma_ "height_nonneg_one" (lean := "TauCeti.PrimePadicIso.HeightLe.nonneg_of_one") (leanDocstring := "TauCeti.PrimePadicIso.HeightLe.nonneg_of_one") (uses := "height_le") (parent := "lattices_and_heights")
:::

:::proof "height_nonneg_one"
Take a witness $`H` for the height of the constant family $`1`. The archimedean bound forces $`H`
to be algebraic. Otherwise a field automorphism of $`\mathbb{C}` could send $`H` to $`H+1`,
and its iterates would have unbounded real part. Let $`n=[\mathbb{Q}(H):\mathbb{Q}]` and take the nonzero rational norm of $`H`.
At every place the norm is a product of $`n` conjugates. Its logarithmic bounds are therefore
$`n\alpha` at infinity and $`n h_\ell \log \ell` at $`\ell`. Sum over the primes containing the
support of the rational norm to apply the product formula. The result is $`0 \le nc`.
:::
