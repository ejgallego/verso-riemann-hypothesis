import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

/-
All declarations retain their own docstrings. The two volume estimates
lead with reviewed Verso statements. The paragraph before `index_le`
states its index convention. Proof prose follows astra-006's notes.
Chapter intro: leading module docstrings of
`New/Reduction/Lattices/TwistedLattice.lean` and `New/Reduction/Lattices/Heights.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Twisted lattices" =>

A {bpref "twisted_lattice"}[twisted lattice] on a complex vector space $`V` is a family of linear maps $`\Theta_\xi` from $`V`
to inner product spaces, one for each twist $`\xi`, with a module of integral vectors at every
$`\iota \mid \ell` in each of these spaces, and coordinates on the space for the trivial twist in
which the inner product has a rational matrix. A twist is a member of an index type $`T`, the
trivial twist is $`1`, and for each prime $`\ell` some twists are called allowed at $`\ell`.

Here $`\iota \mid \ell` denotes a pair of a prime $`\ell` and an isomorphism
$`\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell`. The valuation ring $`\mathcal{O}_\iota`
on $`\mathbb{C}` comes from this isomorphism. A number $`x` is integral at $`\iota` if
$`\|\iota(x)\|_\ell \le 1`, and $`\bar\iota(z) = \iota(\bar z)`. A vector of $`V` is
{bpref "integral_vectors"}[integral] at $`\iota \mid \ell` if its images are integral for *all*
twists allowed at $`\ell`. The {bpref "index_le"}[index bound] measures
the loss needed to make a family integral under all allowed lifts. The
{bpref "covolume_le"}[covolume bound] controls the Gram determinant of the trivial lift
after each field automorphism $`\sigma` of $`\mathbb{C}` is applied to its coordinates.
For finite-dimensional $`V`, the {bpref "twisted_lattice_volume"}[volume] $`Z(\xi)` is the
Gram determinant of the images under $`\Theta_\xi` of an orthonormal basis of $`V`. If the target of $`\Theta_\xi` is also
finite-dimensional, this equals $`\det(\Theta_\xi^* \Theta_\xi)`.

{bpref "height_le"}[Heights] are taken over all places. A family $`x_\iota`, with one complex
number for each $`\iota`, has height at most $`b` if there are a *single* multiplier $`H \ne 0` and numbers
$`\alpha` and $`h_\ell \ge 0` such that the absolute value of $`H` after every field automorphism
of $`\mathbb{C}` is at most $`e^\alpha`, each
$`\|\iota(H x_\iota)\|_\ell` is at most $`\ell^{h_\ell}`, and
$`\alpha + \sum_{\ell \in U} h_\ell \log \ell \le b` for every finite set $`U` of primes. The
multiplier, and so the bound at infinity, is shared by all pairs. The family and its chosen
twist may vary with the pair. The product formula makes the
{bpref "height_nonneg_one"}[height of the constant family with value one] nonnegative. It is used in the
{bpref "covolume_add_index_nonneg"}[covolume and index comparison] behind
{bpref "long_forms"}[Theorem C] for the {bpref "target_lattice"}[target forms].

:::definition "twisted_lattice" (lean := "New.TwistedLattice") (leanDocstring := "New.TwistedLattice") (parent := "lattices_and_heights")
:::

:::definition "integral_vectors" (lean := "New.TwistedLattice.integralVectors") (leanDocstring := "New.TwistedLattice.integralVectors") (uses := "twisted_lattice") (parent := "lattices_and_heights")
:::

In the index below, the family $`y : S \to V` has a finite index type. There is one function
$`e`, nonnegative on all naturals, with $`\sum_{\ell \in U} e(\ell) \log \ell \le \delta` for every
finite set $`U` of primes. For every $`\iota \mid \ell` there is a square matrix $`u` over
$`\mathcal{O}_\iota` with $`\ell^{-e(\ell)} \le \|\iota(\det u)\|_\ell` such that every row
combination $`\sum_k u_{ik} y_k` lies in the integral vectors at $`\iota`. The matrix may vary with
$`\iota` and works simultaneously for all twists allowed at $`\ell`.

{grh_figure "twists"}

A diagonal carrying matrix corresponds to clearing the vectors one at a time. Allowing
row combinations lets the determinant account for the family as a whole.

:::definition "index_le" (lean := "New.TwistedLattice.IndexLe") (leanDocstring := "New.TwistedLattice.IndexLe") (uses := "twisted_lattice, integral_vectors") (parent := "lattices_and_heights")
:::

:::definition "norm_sq_at" (lean := "New.TwistedLattice.normSqAt") (leanDocstring := "New.TwistedLattice.normSqAt") (uses := "twisted_lattice") (parent := "lattices_and_heights")
:::

:::definition "covolume_le" (lean := "New.TwistedLattice.CovolumeLe") (leanDocstring := "New.TwistedLattice.CovolumeLe") (uses := "twisted_lattice") (parent := "lattices_and_heights")
:::

:::lemma_ "index_le_of_colength" (lean := "New.TwistedLattice.indexLe_of_colengthDvd") (leanDocstring := "New.TwistedLattice.indexLe_of_colengthDvd") (uses := "colength_dvd, twisted_lattice, integral_vectors, index_le") (parent := "lattices_and_heights")
:::

:::proof "index_le_of_colength"
Apply the {bpref "colength_dvd"}[colength bound] to the given family at each pair $`\iota` above $`\ell`. The
matrix makes the row combinations integral and its determinant divides $`\ell^j`.
Over the valuation ring this gives an $`\ell`-adic determinant norm at least $`\ell^{-j}`,
which is at least $`\ell^{-e(\ell)}`. The bound for each finite sum of $`e(\ell)\log\ell`
is the global index budget.
:::

:::lemma_ "index_le_sum_elim" (lean := "New.TwistedLattice.IndexLe.sumElim") (leanDocstring := "New.TwistedLattice.IndexLe.sumElim") (uses := "twisted_lattice, index_le") (parent := "lattices_and_heights")
:::

:::proof "index_le_sum_elim" (uses := "integral_vectors")
Choose the two loss functions $`e, e'` and add them pointwise; summing over a finite set of primes
gives the bound $`\delta + \delta'`. At each $`\iota` choose the two carrying matrices and put them
in diagonal blocks. Their determinants multiply, and each row still gives an integral vector, which
proves the index bound for the concatenated family.
:::

:::lemma_ "index_le_card_mul" (lean := "New.TwistedLattice.indexLe_card_mul") (leanDocstring := "New.TwistedLattice.indexLe_card_mul") (uses := "twisted_lattice, index_le") (parent := "lattices_and_heights")
:::

:::proof "index_le_card_mul" (uses := "integral_vectors, index_le_sum_elim")
Induct on the finite set $`t`. If $`t` is empty, the covering hypothesis forces the index type of
$`y` to be empty, and zero local losses with the identity matrix witness the bound. When adjoining
$`s`, split the indices according to whether $`y_i \in A_s`, and reindex that subfamily by
$`\mathrm{Fin}(m)` to apply the hypothesis on $`A_s`. The remaining entries are covered by the old
$`t`, so induction bounds their index. Reassembling, by invariance under reindexing and
{bpref "index_le_sum_elim"}[additivity of the bounds], gives $`\delta + \#t \cdot \delta`. The argument permits overlapping sets $`A_s`.
:::

:::lemma_ "covolume_le_of_norm_sq_at_le" (lean := "New.TwistedLattice.covolumeLe_of_normSqAt_le") (leanDocstring := "New.TwistedLattice.covolumeLe_of_normSqAt_le") (uses := "twisted_lattice, norm_sq_at, covolume_le") (parent := "lattices_and_heights")
:::

:::proof "covolume_le_of_norm_sq_at_le"
Fix $`\sigma` and form the Gram matrix of the coordinate vectors of the untwisted lifts after
applying $`\sigma`. The positive definite form gives a positive semidefinite Gram matrix, and
Hadamard's inequality bounds its absolute determinant by the product of its diagonal entries. These
are the nonnegative squared norms, each at most $`e^h`, so the product is at most $`e^{nh}`, for
every $`\sigma`.
:::

:::definition "twisted_lattice_volume" (lean := "New.TwistedLattice.volume") (leanDocstring := "New.TwistedLattice.volume") (uses := "twisted_lattice") (parent := "lattices_and_heights")
:::

:::lemma_ "height_scaled_gram" (lean := "New.TwistedLattice.heightLe_pow_mul_det_gram") (leanDocstring := "New.TwistedLattice.heightLe_pow_mul_det_gram") (uses := "height_le, twisted_lattice, index_le") (parent := "lattices_and_heights")
:::

:::proof "height_scaled_gram" (uses := "height_of_local_bounds, integral_vectors")
At a pair $`\iota` use its index matrix and the index matrix at $`\bar\iota`. Both are
valid for the selected twist because the two pairs have the same prime. Extend them
by diagonal blocks for the clearing scalar of the added vectors. The Gram matrix
pairs these two integral families, so its transformed determinant is integral.
Undoing the index matrices costs at most $`2e(\ell)\log\ell` and leaves the scaled Gram
determinant in the statement. {bpref "height_of_local_bounds"}[Sum the local bounds] to obtain
the height estimate.
:::

:::lemma_ "height_volume_div" (lean := "New.TwistedLattice.heightLe_volume_div") (leanDocstring := "New.TwistedLattice.heightLe_volume_div") (uses := "height_le, twisted_lattice, index_le, covolume_le, twisted_lattice_volume") (parent := "lattices_and_heights")
Let $`y` and $`z` together form a basis of a finite-dimensional complex inner
product space $`V` with a twisted lattice. Write $`n'` for the number of
vectors in $`z`. Under the hypotheses below, the family of forward ratios
$`Z(\xi_\iota)/Z(1)` has height at most
$$`c+2\delta+n'b_{\mathrm{denom}}.`

The lattice gives complex linear lifts $`\Theta_\xi` from $`V` to inner
product spaces, allowed twists at each prime and integral submodules
in the lift spaces at each $`\iota`. For every prime $`\ell` and field
isomorphism $`\iota:\mathbb C\to\overline{\mathbb Q_\ell}` choose a twist
$`\xi_\iota` allowed at $`\ell`. Write $`Z(\xi)` for the Gram determinant of
the images of an orthonormal basis of $`V` under $`\Theta_\xi`, and $`1`
for the trivial twist. The ratio is defined even for noninjective lifts,
with $`x/0=0` when $`Z(1)=0`.

For every field automorphism $`\sigma` of $`\mathbb C` apply $`\sigma` to the
untwisted lift coordinates of the whole basis $`y,z`. Assume that the Gram
matrix in the rational metric satisfies $`|\det\mathrm{Gram}|\le\exp(c)`.
When the determinant is nonzero, $`c` bounds the logarithm of the squared
covolume of the resulting family.

Assume $`y` has logarithmic index at most $`\delta`. Thus there are
nonnegative losses $`e(\ell)` with $`\sum_{\ell\in F} e(\ell)\log\ell\le\delta`
for every finite set $`F` of primes. At each $`\iota` over $`\ell` a square
matrix $`u` over the valuation ring satisfies
$`\|\iota(\det u)\|_\ell\ge\ell^{-e(\ell)}`. Its row combinations of $`y`
lift integrally at $`\iota` under every twist allowed at $`\ell`.

For each $`\iota` suppose there is a nonzero complex number $`\gamma_\iota`
such that every $`\gamma_\iota\Theta_{\xi_\iota}z_i` is integral both at
$`\iota` and at $`\iota` composed with complex conjugation. The family
$`|\gamma_\iota|^{-2}` must have height at most $`b_{\mathrm{denom}}`.

A family $`v_\iota` has height at most $`H` if there are a nonzero complex
multiplier $`A`, a real $`\alpha` and nonnegative reals $`h_\ell` with
$`|\sigma(A)|\le\exp(\alpha)` for every field automorphism $`\sigma` of
$`\mathbb C`, $`\|\iota(Av_\iota)\|_\ell\le\ell^{h_\ell}` for every $`\iota`
over $`\ell` and $`\alpha+\sum_{\ell\in F}h_\ell\log\ell\le H` for every
finite set $`F` of primes.
:::

:::proof "height_volume_div" (uses := "height_scaled_gram")
For the completed basis write $`G(\xi)` for the Gram determinant after the lift.
The untwisted covolume bounds the height of the constant family $`G(1)^{-1}` by $`a`
(with $`0^{-1}=0` when the untwisted Gram determinant vanishes).
Multiply it by the {bpref "height_scaled_gram"}[family of scaled twisted Gram determinants]
of height at most $`2\delta` and the $`n'`-th power of $`|\gamma_\iota|^{-2}`, of height at most $`n'b_{\mathrm{denom}}`.
The clearing scalars cancel. Each $`G(\xi)` is $`Z(\xi)` times the Gram determinant of
the basis in $`V`, so their ratio is the forward volume ratio.
:::

:::theorem "covolume_add_index_nonneg" (lean := "New.TwistedLattice.covolume_add_index_nonneg") (leanDocstring := "New.TwistedLattice.covolume_add_index_nonneg") (uses := "height_le, twisted_lattice, index_le, norm_sq_at, covolume_le, twisted_lattice_volume") (parent := "lattices_and_heights")
Let a twisted lattice on a finite-dimensional complex inner product space
have injective untwisted lift. Write $`\Theta_\xi` for the lift at twist
$`\xi` and $`1` for the trivial twist. Let $`y` and $`z` together form a basis
with $`n'` vectors in $`z`. For every prime $`\ell` and field isomorphism
$`\iota:\mathbb C\to\overline{\mathbb Q_\ell}` choose a twist $`\xi_\iota`
allowed at $`\ell`. Let $`Z(\xi)` be the Gram determinant of the images of an
orthonormal basis under $`\Theta_\xi`. Assume $`Z(\xi_\iota)\ne0` for each $`\iota`.

Suppose $`c` bounds the logarithm of the squared covolume of the untwisted
lifts of $`y` after each field automorphism of $`\mathbb C` acts on their
coordinates. In the rational Gram metric the resulting Gram determinant
has absolute value at most $`\exp(c)`.

Assume $`y` has logarithmic index at most $`\delta`. Thus there are
nonnegative losses $`e(\ell)` with $`\sum_{\ell\in F} e(\ell)\log\ell\le\delta`
for every finite set $`F` of primes. At each $`\iota` over $`\ell` a square
matrix $`u` over the valuation ring satisfies
$`\|\iota(\det u)\|_\ell\ge\ell^{-e(\ell)}`. Its row combinations of $`y`
lift integrally at $`\iota` under every twist allowed at $`\ell`.

At each $`\iota` assume a nonzero complex $`\gamma_\iota` clears the
denominators of every $`\Theta_{\xi_\iota}z_i` both at $`\iota` and at
$`\iota` composed with complex conjugation. After any field automorphism
acts on the coordinates of any untwisted lift $`\Theta_1 z_i`, its squared
norm in the rational Gram metric is at most $`\exp(b_{\mathrm{short}})`.

Suppose the families $`|\gamma_\iota|^{-2}` and $`Z(1)/Z(\xi_\iota)` have
height at most $`b_{\mathrm{denom}}` and $`b_{\mathrm{volume}}` respectively.

A family $`v_\iota` has height at most $`H` if there are a nonzero complex
multiplier $`A`, a real $`\alpha` and nonnegative reals $`h_\ell` with
$`|\sigma(A)|\le\exp(\alpha)` for every field automorphism $`\sigma` of
$`\mathbb C`, $`\|\iota(Av_\iota)\|_\ell\le\ell^{h_\ell}` for every $`\iota`
over $`\ell` and $`\alpha+\sum_{\ell\in F}h_\ell\log\ell\le H` for every
finite set $`F` of primes.

Then
$$`\begin{aligned}
0&\le c+2\delta+b_{\mathrm{volume}}\\
&\quad+n'(b_{\mathrm{short}}+b_{\mathrm{denom}}).
\end{aligned}`
:::

:::proof "covolume_add_index_nonneg" (uses := "height_nonneg_one, covolume_le_of_norm_sq_at_le, height_volume_div")
Use the {bpref "covolume_le_of_norm_sq_at_le"}[covolume estimate from Hadamard's inequality]
for the added vectors $`z`. Fischer's inequality bounds the covolume of the completed basis by
$`c+n'b_{\mathrm{short}}`. Apply the {bpref "height_volume_div"}[forward height estimate] with
this covolume and
multiply by the given inverse volume ratio. The two ratios use the same twist at each
pair and their product is the constant family $`1`. The resulting height bound is
$$`c+2\delta+n'(b_{\mathrm{short}}+b_{\mathrm{denom}})+b_{\mathrm{volume}}.`
{bpref "height_nonneg_one"}[The product formula for the constant family] makes this bound nonnegative.
:::
