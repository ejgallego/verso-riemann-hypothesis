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

In the lower bound below, $`V` is a finite-dimensional complex inner product space, every
$`\Theta_\xi` is injective, and $`y` and $`z` have lengths $`n` and $`n'`: their concatenation is
complex-linearly independent and $`\dim_{\mathbb{C}} V = n + n'`. For each $`\iota`, the twist
$`\xi_\iota = \theta(\iota)` is allowed at the prime of $`\iota`; there is one choice for each *pair*
$`\iota`, not one per prime. A scalar $`\gamma(\xi) \ne 0` is given for every twist, and for every
$`i`, $`\iota` and $`\xi` allowed at the prime of $`\iota`, $`\gamma(\xi) \Theta_\xi z_i` lies in
the local lattice at $`\iota`. The bound $`\|\Theta_1 z_i\|_\sigma^2 \le e^{b_{\mathrm{short}}}`
holds for every $`i` and $`\sigma`.

:::theorem "covolume_add_index_nonneg" (lean := "New.TwistedLattice.covolume_add_index_nonneg") (leanDocstring := "New.TwistedLattice.covolume_add_index_nonneg") (uses := "twisted_lattice, index_le, norm_sq_at, covolume_le")
:::

:::proof "covolume_add_index_nonneg"
Write $`\Gamma_\xi` for the Gram determinant of the lifts of the completed basis, and set
$`a_\iota = |\gamma(\theta(\iota))|^2`. The change-of-volume identity for Gram determinants gives
$$`\Gamma_1 = \left(a_\iota^{n'} \Gamma_{\theta(\iota)}\right) \left(a_\iota^{-1}\right)^{n'} \frac{Z(1)}{Z(\theta(\iota))},`
where injectivity makes the volume denominator nonzero. The index matrices at $`\iota` and
$`\bar\iota` give the first factor height at most $`2\delta`; both use the same chosen twist
$`\theta(\iota)`, because the two places have the same prime and the auxiliary integrality holds for
every allowed twist. Multiplying heights and bounding the $`n'`-th power give the constant family
$`\Gamma_1` height at most $`H = 2\delta + n' b_{\mathrm{denom}} + b_{\mathrm{volume}}`.
Independence and injectivity at $`1` give $`\Gamma_1 \ne 0`. Adjoining the short vectors by Fischer's
and Hadamard's inequalities, and then bounding the conjugates of the determinant, give
$`\|\sigma(\Gamma_1)\| \le e^{c + n' b_{\mathrm{short}}}` for all $`\sigma`. The product formula
gives $`-H \le c + n' b_{\mathrm{short}}`, which rearranges to the stated inequality.
:::
