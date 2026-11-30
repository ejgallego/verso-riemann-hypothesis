import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). The paragraphs before `index_le` and
`covolume_add_index_nonneg` are consumer prose stating the exact index
convention and lower-bound hypotheses (astra-006), which the docstrings leave
implicit. Proof prose follows astra-006's proof notes.
Chapter intro: leading module docstrings of
`New/Reduction/Lattices/TwistedLattice.lean` and `New/Reduction/Lattices/Heights.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Twisted lattices" =>

A twisted lattice on a complex vector space $`V` is a family of linear maps $`\Theta_\xi` from $`V`
to inner product spaces, one for each twist $`\xi`, with a module of integral vectors at every
$`\iota \mid \ell` in each of these spaces, and coordinates on the space for the trivial twist in
which the inner product has a rational matrix. A twist is a member of an index type $`T`, the
trivial twist is $`1`, and for each prime $`\ell` some twists are called allowed at $`\ell`.

Here $`\iota \mid \ell` denotes a pair of a prime $`\ell` and an isomorphism
$`\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell`; $`\mathcal{O}_\iota` is its valuation ring,
a number $`x` is integral at $`\iota` if $`\|\iota(x)\|_\ell \le 1`, and $`\bar\iota(z) = \iota(\bar z)`.
A vector of $`V` is integral at $`\iota \mid \ell` if its images for *all* twists allowed at $`\ell`
are. The index of a family measures the loss needed to make it integral under all allowed lifts.
The covolume refers to the trivial twist alone: it controls the Gram determinants of the
coordinates of the trivial lift after each field automorphism $`\sigma` of $`\mathbb{C}` is
applied to them. For finite-dimensional $`V`, $`Z(\xi)` is the Gram determinant of the images under
$`\Theta_\xi` of an orthonormal basis of $`V`. If the target of $`\Theta_\xi` is also
finite-dimensional, this equals $`\det(\Theta_\xi^* \Theta_\xi)`.

Heights are taken over all places. A family $`x_\iota`, with one complex number for each
$`\iota`, has height at most $`b` if there are a *single* multiplier $`H \ne 0` and numbers
$`\alpha` and $`h_\ell \ge 0` such that all conjugates of $`H` are bounded by $`e^\alpha`, each
$`\|\iota(H x_\iota)\|_\ell` is at most $`\ell^{h_\ell}`, and
$`\alpha + \sum_{\ell \in U} h_\ell \log \ell \le b` for every finite set $`U` of primes. The
multiplier, and so the bound at infinity, does not depend on $`\iota`, while $`x_\iota` may; so each
prime may use its own twist. By the product formula, the constant family $`1` has height at least
$`0`, which compares the height and the conjugates of one Gram determinant.

:::definition "twisted_lattice" (lean := "New.TwistedLattice") (leanDocstring := "New.TwistedLattice")
:::

:::definition "integral_vectors" (lean := "New.TwistedLattice.integralVectors") (leanDocstring := "New.TwistedLattice.integralVectors") (uses := "twisted_lattice")
:::

In the index below, the family $`y : S \to V` has a finite index type. There is one function
$`e`, nonnegative on all naturals, with $`\sum_{\ell \in U} e(\ell) \log \ell \le \delta` for every
finite set $`U` of primes. For every $`\iota \mid \ell` there is a square matrix $`u` over
$`\mathcal{O}_\iota` with $`\ell^{-e(\ell)} \le \|\iota(\det u)\|_\ell` such that every row
combination $`\sum_k u_{ik} y_k` lies in the integral vectors at $`\iota`. The matrix may vary with
$`\iota` and works simultaneously for all twists allowed at $`\ell`.

:::definition "index_le" (lean := "New.TwistedLattice.IndexLe") (leanDocstring := "New.TwistedLattice.IndexLe") (uses := "twisted_lattice, integral_vectors")
:::

:::definition "norm_sq_at" (lean := "New.TwistedLattice.normSqAt") (leanDocstring := "New.TwistedLattice.normSqAt") (uses := "twisted_lattice")
:::

:::definition "covolume_le" (lean := "New.TwistedLattice.CovolumeLe") (leanDocstring := "New.TwistedLattice.CovolumeLe") (uses := "twisted_lattice")
:::

:::lemma_ "index_le_of_colength" (lean := "New.TwistedLattice.indexLe_of_colengthDvd") (leanDocstring := "New.TwistedLattice.indexLe_of_colengthDvd") (uses := "colength_dvd, twisted_lattice, integral_vectors, index_le")
:::

:::proof "index_le_of_colength"
Apply the colength bound to the given family at each pair $`\iota` above $`\ell`. The
matrix makes the row combinations integral and its determinant divides $`\ell^j`.
Over the valuation ring this gives an $`\ell`-adic determinant norm at least $`\ell^{-j}`,
which is at least $`\ell^{-e(\ell)}`. The bound for each finite sum of $`e(\ell)\log\ell`
is the global index budget.
:::

:::lemma_ "index_le_sum_elim" (lean := "New.TwistedLattice.IndexLe.sumElim") (leanDocstring := "New.TwistedLattice.IndexLe.sumElim") (uses := "twisted_lattice, index_le")
:::

:::proof "index_le_sum_elim" (uses := "integral_vectors")
Choose the two loss functions $`e, e'` and add them pointwise; summing over a finite set of primes
gives the bound $`\delta + \delta'`. At each $`\iota` choose the two carrying matrices and put them
in diagonal blocks. Their determinants multiply, and each row still gives an integral vector, which
proves the index bound for the concatenated family.
:::

:::lemma_ "index_le_card_mul" (lean := "New.TwistedLattice.indexLe_card_mul") (leanDocstring := "New.TwistedLattice.indexLe_card_mul") (uses := "twisted_lattice, index_le")
:::

:::proof "index_le_card_mul" (uses := "integral_vectors, index_le_sum_elim")
Induct on the finite set $`t`. If $`t` is empty, the covering hypothesis forces the index type of
$`y` to be empty, and zero local losses with the identity matrix witness the bound. When adjoining
$`s`, split the indices according to whether $`y_i \in A_s`, and reindex that subfamily by
$`\mathrm{Fin}(m)` to apply the hypothesis on $`A_s`. The remaining entries are covered by the old
$`t`, so induction bounds their index. Reassembling, by invariance under reindexing and the bound
for a union, gives $`\delta + \#t \cdot \delta`. The argument permits overlapping sets $`A_s`.
:::

:::lemma_ "covolume_le_of_norm_sq_at_le" (lean := "New.TwistedLattice.covolumeLe_of_normSqAt_le") (leanDocstring := "New.TwistedLattice.covolumeLe_of_normSqAt_le") (uses := "twisted_lattice, norm_sq_at, covolume_le")
:::

:::proof "covolume_le_of_norm_sq_at_le"
Fix $`\sigma` and form the Gram matrix of the coordinate vectors of the untwisted lifts after
applying $`\sigma`. The positive definite form gives a positive semidefinite Gram matrix, and
Hadamard's inequality bounds its absolute determinant by the product of its diagonal entries. These
are the nonnegative squared norms, each at most $`e^h`, so the product is at most $`e^{nh}`, for
every $`\sigma`.
:::

:::definition "twisted_lattice_volume" (lean := "New.TwistedLattice.volume") (leanDocstring := "New.TwistedLattice.volume") (uses := "twisted_lattice")
:::

:::lemma_ "height_scaled_gram" (lean := "New.TwistedLattice.heightLe_pow_mul_det_gram") (leanDocstring := "New.TwistedLattice.heightLe_pow_mul_det_gram") (uses := "height_le, twisted_lattice, index_le")
:::

:::proof "height_scaled_gram" (uses := "height_of_local_bounds, integral_vectors")
At a pair $`\iota` use its index matrix and the index matrix at $`\bar\iota`. Both are
valid for the selected twist because the two pairs have the same prime. Extend them
by diagonal blocks for the clearing scalar of the added vectors. The Gram matrix
pairs these two integral families, so its transformed determinant is integral.
Undoing the index matrices costs at most $`2e(\ell)\log\ell` and leaves the scaled Gram
determinant in the statement. Sum the local bounds to obtain the height estimate.
:::

:::lemma_ "height_volume_div" (lean := "New.TwistedLattice.heightLe_volume_div") (leanDocstring := "New.TwistedLattice.heightLe_volume_div") (uses := "height_le, twisted_lattice, index_le, covolume_le, twisted_lattice_volume")
:::

:::proof "height_volume_div" (uses := "height_scaled_gram")
For the completed basis write $`G(\xi)` for the Gram determinant after the lift.
The untwisted covolume bounds the height of the constant inverse $`G(1)^{-1}` by $`a`.
Multiply it by the family of scaled twisted Gram determinants of height at most $`2\delta`
and the $`n'`-th power of $`|\gamma_\iota|^{-2}`, of height at most $`n'b_{\mathrm{denom}}`.
The clearing scalars cancel. Each $`G(\xi)` is $`Z(\xi)` times the Gram determinant of
the basis in $`V`, so their ratio is the forward volume ratio.
:::

In the lower bound, the concatenation of the families $`y` and $`z`, of lengths $`n` and $`n'`,
is a basis of $`V`. The untwisted lift $`\Theta_1` is injective, and every selected volume
$`Z(\xi_\iota)` is nonzero. The twist $`\xi_\iota` is allowed at the prime of $`\iota`.
At each pair $`\iota` a scalar $`\gamma_\iota\ne0` makes each $`\gamma_\iota \Theta_{\xi_\iota}z_i` integral at both $`\iota` and $`\bar\iota`.
The trivial lifts of $`z_i` have squared norms at most $`e^{b_{\mathrm{short}}}` at every
conjugate.

:::theorem "covolume_add_index_nonneg" (lean := "New.TwistedLattice.covolume_add_index_nonneg") (leanDocstring := "New.TwistedLattice.covolume_add_index_nonneg") (uses := "height_le, twisted_lattice, index_le, norm_sq_at, covolume_le, twisted_lattice_volume")
:::

:::proof "covolume_add_index_nonneg" (uses := "height_nonneg_one, covolume_le_of_norm_sq_at_le, height_volume_div")
Hadamard's inequality bounds the covolume of $`z` by the sum of its logarithmic squared
norms. Fischer's inequality then bounds the covolume of the completed basis by
$`c+n'b_{\mathrm{short}}`. Apply the forward height estimate with this covolume and
multiply by the given inverse volume ratio. The two ratios use the same twist at each
pair and their product is the constant family $`1`. The resulting height bound is
$$`c+2\delta+n'(b_{\mathrm{short}}+b_{\mathrm{denom}})+b_{\mathrm{volume}}.`
The product formula makes this bound nonnegative.
:::
