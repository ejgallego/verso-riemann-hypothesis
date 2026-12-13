import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import GRHBlueprint.Diagrams
import GRHBlueprint.Realizations
import GRHBlueprint.Chapters.CriticalLine
import GRHBlueprint.Chapters.OneSidedBound
import GRHBlueprint.Chapters.MainInequality
import GRHBlueprint.Chapters.ShortAndEnough
import GRHBlueprint.Chapters.UpperBound
import GRHBlueprint.Chapters.Spanning
import GRHBlueprint.Chapters.LongForms
import GRHBlueprint.Chapters.LowerBound
import GRHBlueprint.Chapters.AdmissibleData
import GRHBlueprint.Chapters.PrimeSums
import GRHBlueprint.Chapters.PrimeRemainders
import GRHBlueprint.Chapters.TwistedLattice
import GRHBlueprint.Chapters.LatticeFoundations

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Verso Doc Elab in
open Verso.Output.Html in
block_extension Block.grhNotationGuideHeading where
  traverse _ _ _ := pure none
  toHtml := some fun _ _ _ _ _ => pure html%{
    <h2 id="notation-guide">Notation guide</h2>
  }
  toTeX := some fun _ _ _ _ _ => pure (.raw "\\section*{Notation guide}\n")

open Verso Doc Elab in
@[block_command]
meta def notation_guide_heading : BlockCommandOf Unit
  | () => ``(Block.other Block.grhNotationGuideHeading #[])

#doc (Manual) "The Generalized Riemann Hypothesis" =>

*Overview*

For a Dirichlet character $`\chi` of modulus $`N\ge1`, where can $`L(s,\chi)` vanish?
The {bpref "public_half_plane"}[half-plane theorem] gives nonvanishing for
$`\operatorname{Re}s>1/2` whenever $`s\ne 1` or $`\chi` is nonprincipal.
The principal character’s $`L`-function has a pole at $`s=1`.
In the open strip $`0<\operatorname{Re}s<1`, the functional equation carries a zero at $`s` for
$`\chi` to a zero at $`1-s` for $`\chi^{-1}`. Hence
{bpref "public_dirichlet_zeros"}[every Dirichlet zero in the strip] has real part $`1/2`,
including the {bpref "public_primitive_zeros"}[zeros of primitive characters].
The character modulo one gives the Riemann zeta function. The formalization proves both
{bpref "public_rh"}[Mathlib’s Riemann Hypothesis] and its
{bpref "public_zeta_zeros"}[explicit formulation for zeta zeros], excluding $`s=1` and the
negative even integers.

*Why three estimates give a prime bound*

Symbols are collected in the [notation guide](#notation-guide).

The analytic problem is to bound a {bpref "prime_remainder"}[weighted prime remainder]
$`R_q(x)` from above. The notation suppresses the prime $`d` used in the weights.
The proof encodes prime sums in automorphic forms. It compares two estimates for the same
family of $`n` independent target forms in a space of complex dimension $`d_T>0`.
For this family, $`V` bounds the logarithm of the squared covolume of the untwisted lifts
and $`\delta` bounds the logarithmic index. The target lattice gives a lower bound on
the sum $`V+2\delta` of these bounds, with the index counted twice.

Write $`M` for the {bpref "main_amount"}[main amount], $`R` for the
{bpref "total_remainder"}[signed total remainder], and $`m` for the number of lifts.
Let $`S=f a(\log b)^4` and $`I=10\log(1+2b^2)\,f a(\log b)^3`, where $`f` counts the infinite
places, $`b` is a place weight, and $`a=xb` is the long order. The lower and upper error
allowances are $`E_C=3S` and $`E_{AB}=S+2I`.

$$`M-E_C\ \le\ \frac{V+2\delta}{d_T}\ \le\ M-\frac{n}{d_T}\,mR+E_{AB}.`

{grh_figure "cancellation"}

* {bpref "short_span"}[Theorem A(a)] gives integral source generators with short lifted images.
  In the size estimate, rational normalization subtracts the finite-place gains, including one copy of the
  $`a`-place excess $`R` for each lift in the chain. For each chosen image the untwisted
  squared norm is at most $`e^{M-mR+S}` after applying any field automorphism to the lift
  coordinates. The {bpref "covolume_le_of_norm_sq_at_le"}[bound from Hadamard’s inequality]
  uses $`n` such bounds to give $`V=n(M-mR+S)`, so the normalized upper bound contains
  $`-(n/d_T)mR`. The logarithmic index bound in {bpref "short_index"}[Theorem A(b)],
  combined with the translate budget in Theorem B, gives $`\delta=d_T I`.
* {bpref "enough_forms"}[Theorem B] finds a small set of translates whose images span almost
  all of the target. They supply $`n` independent forms with $`(1-4/b^2)d_T\le n\le d_T`.
  At the chosen scale this gives $`n\ge 7d_T/8`. This is where the
  {bpref "good_poincare_spread"}[second-moment estimate for the Poincaré map] enters.
* {bpref "long_forms"}[Theorem C] bounds $`V+2\delta` from below for that same family.
  Completing it to a basis and comparing {bpref "chain_determinant"}[determinants of twisted lifts]
  gives the lower bound. The factor two comes from the two slots of the Gram matrix.

On the upper side, $`n\le d_T` lets us replace $`(n/d_T)(M+S)` by $`M+S` because the
{bpref "main_amount_nonneg"}[main amount is nonnegative] and $`S\ge0`.
Canceling $`M` gives $`(n/d_T)mR\le E_C+E_{AB}`. Since $`n/d_T\ge7/8` and the allowances
are nonnegative, $`mR\le (8/7)(E_C+E_{AB})`. The scale bounds give $`E_C+E_{AB}\le49S` and $`56\le\log b`, yielding the
{bpref "main_inequality"}[main inequality] $`mR\le f a(\log b)^5`.

The {bpref "total_remainder_eq"}[prime-sum identity] expresses $`R` in terms of the analytic
remainders at two cut-offs. Choosing {bpref "eventually_exists_data"}[admissible data at large scales]
then gives the {bpref "one_sided_bound"}[one-sided bound]. For a character modulo $`N`, take
$`q=18480N`. For every prime $`d\equiv q/2-1\pmod q` and every $`\varepsilon>0`,
$`R_q(x)\le(128\varphi(q)+32)x^{-1/2+\varepsilon}` for all sufficiently large real $`x`.
At fixed modulus the threshold may depend on $`d` and $`\varepsilon`.
The {bpref "one_sided_criterion"}[nonvanishing criterion] uses the bounds across this class to prove nonvanishing for the induced character away from
$`s=1`. Factoring off the extra Euler factors gives nonvanishing for the original character.
At $`s=1` Dirichlet’s theorem handles nonprincipal characters.

*Trust and axioms*

The [public propositions](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Statements.lean)
give the quantifiers and pole exceptions. The
[five public theorems](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Main.lean)
are checked against the pinned Lean development. Across the 116 declarations shown here,
the dependency checks find zero uses of `sorry` and exactly three axioms,
`propext`, `Classical.choice`, and `Quot.sound`.

*Reading roadmap*

{grh_figure "spine"}

1. *Destination and reduction.* Start with the
   {bpref "dirichlet_reflection"}[reflection step for zeros on the critical line], then follow
   the {bpref "grh_half_plane"}[half-plane theorem] back to the
   {bpref "main_inequality"}[cancellation].
2. *The three pillars.* Follow the {bpref "seesaw_identity"}[seesaw identity] behind Theorem A,
   the {bpref "filling_second_moment"}[second moment] behind Theorem B, and the
   {bpref "exchange_identity"}[exchange identity] behind Theorem C.
3. *Foundations and analytic setup.* For the definitions, open the
   {bpref "admissible_data"}[admissible data], the {bpref "prime_sum"}[prime sum], and the
   {bpref "twisted_lattice"}[twisted lattice] with its {bpref "height_le"}[height bound].

Chapter 4 states Theorems A and B, and Chapters 5 and 6 give their inputs. Chapter 7 states
Theorem C, and Chapter 8 supplies its determinant argument.

:::group "public_conclusions"
Public conclusions
:::

:::group "analytic_reduction"
Analytic reduction
:::

:::group "central_inequality"
Main inequality
:::

:::group "upper_bound"
Upper bound (Theorem A)
:::

:::group "second_moment"
Spanning (Theorem B)
:::

:::group "determinant_bound"
Lower bound (Theorem C)
:::

:::group "data_and_prime_sums"
Data and prime sums
:::

:::group "lattices_and_heights"
Lattices and heights
:::

::::paragraph
{notation_guide_heading}

:::table +header (tag := "notation-parameters") (align := left)
*
  * Parameters and scales
  * Meaning
*
  * $`q_0`
  * Base modulus, a positive multiple of $`18480` in the {bpref "admissible_data"}[admissible data].
*
  * $`d`
  * Prime with $`d\equiv q_0/2-1\pmod{q_0}`. It defines $`K=\mathbb Q(\sqrt{-d})` and the
    {bpref "lambda_k_residue_class"}[quadratic weights].
*
  * $`q_1`
  * Order of the root of unity generating $`E=K(\zeta_{q_1})` over $`K`.
    The {bpref "admissible_data"}[infinite places of $`E`] correspond to units modulo $`q_1`.
*
  * $`N`
  * The positive modulus of a Dirichlet character in the {bpref "public_half_plane"}[public statements].
    In the lift chapters, $`N` is the additional level prime used to define the
    {bpref "ramified_source_forms"}[ramified source forms].
*
  * $`q`
  * The modulus in $`R_q`. The {bpref "total_remainder_eq"}[remainder identity] uses $`q=q_0` and
    $`q=1`. For a Dirichlet character modulo $`N`, the {bpref "grh_half_plane"}[nonvanishing proof]
    takes $`q_0=18480N`.
*
  * Principal level
  * The product of the two level primes $`p_0p_1`. It is written $`M` in the
    {bpref "jet_size"}[jet-size formula] and the {bpref "upper_chain_datum"}[upper chain datum].
    The {bpref "poincare_amplitude_blocks"}[spanning argument] uses $`J` for its principal-level subgroup.
*
  * $`x, x_1`
  * Original and larger cut-offs in the {bpref "total_remainder_eq"}[remainder identity].
    The data have $`x^{1000}\le x_1`.
*
  * $`b, a`
  * The $`b`-place weight and the long derivative order $`a=xb`. The
    {bpref "admissible_data"}[scales] have $`x_1^{100}\le b` and $`(\log b)^{100}\le x`.
*
  * $`m, k`
  * Number of lifts in a chain and rank of the Hermitian space $`X_0` underlying
    the {bpref "ramified_source_forms"}[ramified source forms]. Here $`m` is a power of two
    and $`k=r+1-m`, where $`r` is the rank of the target Hermitian space $`Y_0`.
*
  * $`f`
  * Number of infinite places of the {bpref "admissible_data"}[field $`E`].
:::

:::table +header (tag := "notation-comparison") (align := left)
*
  * Main comparison terms
  * Meaning
*
  * $`M`
  * The {bpref "main_amount"}[main amount], $`mk` times the cost of one direction.
    The lift chapters also use $`M` for the principal level above.
*
  * $`R`
  * The {bpref "total_remainder"}[signed total remainder], obtained by subtracting the expected
    term from the order-$`a` prime sum at each $`a`-place and adding the differences.
*
  * $`d_T, n`
  * Complex dimension of the {bpref "target_lattice"}[target space] and number of independent
    target forms chosen in the {bpref "main_inequality"}[comparison].
*
  * $`V`
  * {bpref "covolume_le"}[Upper bound] on the logarithm of the squared covolume of the untwisted lifts,
    after any field automorphism is applied to their coordinates.
*
  * $`\delta`
  * {bpref "index_le"}[Logarithmic index bound] for the same family. It enters twice because the
    carrying matrix acts on both slots of the Gram matrix.
*
  * $`S`
  * {bpref "short_span"}[Size allowance] $`fa(\log b)^4` per selected form.
*
  * $`I`
  * Index allowance per target dimension, $`10\log(1+2b^2)\,fa(\log b)^3`, from
    {bpref "short_index"}[the index theorem] and {bpref "enough_forms"}[the translate budget].
*
  * $`E_C, E_{AB}`
  * Error allowances per target dimension in the {bpref "main_inequality"}[comparison].
    The lower allowance is $`3S` and the upper allowance is $`S+2I`.
:::

:::table +header (tag := "notation-places") (align := left)
*
  * Places and prime sums
  * Meaning
*
  * $`a`-places
  * All {bpref "admissible_data"}[infinite places] of class $`1` modulo $`q_0`.
    The prime sums defining $`R` use the long order $`a` there.
*
  * $`b`-places
  * A {bpref "sparse_place_set"}[sparse subset] of class $`-1` modulo $`q_0`.
    They have weight $`b`, and all other places have weight $`a/x_1`.
*
  * $`R_q(y)`
  * The {bpref "prime_remainder"}[weighted prime remainder] at cut-off $`y` for a sum over
    integers congruent to $`1` modulo $`q`. The notation suppresses the auxiliary prime $`d`
    used in the quadratic weights.
*
  * Idle direction
  * A further derivative direction in the size estimate. The $`k-1` rows $`0<i<k` have
    main order $`\kappa(\tau)` at place $`\tau`. The main amount charges $`k` copies of the
    {bpref "direction_amount"}[direction cost] per lift.
*
  * Exceptional prime
  * A prime $`p\not\equiv\pm1\pmod m`, inert in $`K`, for which the order of $`-p` modulo $`q_0` is
    odd and at most $`\lceil\log_p m\rceil`. Below $`x_1` the local proof uses
    {bpref "marked_frobenius_cycle"}[marked places].
:::

:::table +header (tag := "notation-lattices") (align := left)
*
  * Forms, lattices, and twists
  * Meaning
*
  * $`X_j, Y_j`
  * Hermitian spaces over $`E` in the upper and lower lift chains of the
    {bpref "seesaw_identity"}[seesaw identity]. The upper chain ends by restriction to $`Y_m`.
*
  * $`T`
  * In $`d_T`, $`T` denotes the {bpref "target_lattice"}[space of good forms] on $`Y_0`.
    In the abstract {bpref "twisted_lattice"}[twisted lattice], $`T` indexes the twists.
*
  * $`c`
  * The nonzero {bpref "seesaw_identity"}[seesaw scalar] for fixed Poincaré data. The lower route
    equals $`c` times the upper route for every twist and ramified source form.
*
  * Filling
  * {bpref "filling"}[Data for unfolding Poincaré inner products] into amplitudes used in the
    second-moment bound.
*
  * $`\xi, \Theta_\xi`
  * A twist and its chain of lifts on {bpref "target_lattice"}[target forms]. A twist is
    allowed at a prime $`\ell` when the norm of its modulus is prime to $`\ell`.
*
  * $`Q`
  * The finite set of places where a twist is tamely ramified. The set is disjoint from its
    conjugate, and its place norms are prime to $`p_0p_1N`.
*
  * $`Z(\xi)`
  * {bpref "twisted_lattice_volume"}[Volume of the twist], the Gram determinant of the
    images under $`\Theta_\xi` of an orthonormal basis of the target.
*
  * $`\iota\mid\ell`
  * A pair consisting of a prime $`\ell` and an isomorphism
    $`\iota:\mathbb C\simeq\overline{\mathbb Q}_\ell`, as used to test
    {bpref "integral_vectors"}[local integrality].
*
  * $`\mathcal O_\iota`
  * The valuation ring on $`\mathbb C` induced by $`\iota`, consisting of numbers whose
    images have $`\ell`-adic norm at most one.
*
  * $`e(\ell)`
  * The nonnegative {bpref "index_le"}[index loss] at a prime $`\ell`, shared by all pairs
    above $`\ell`. Its sum with weights $`\log\ell` over any finite set of primes is at most $`\delta`.
*
  * Carrying matrix
  * A square matrix over the valuation ring at a prime and isomorphism pair $`\iota`.
    Its row combinations have integral lifts at $`\iota` for every allowed twist, and its
    determinant controls the {bpref "index_le"}[index loss].
:::
::::

{include 0 GRHBlueprint.Chapters.CriticalLine}
{include 0 GRHBlueprint.Chapters.OneSidedBound}
{include 0 GRHBlueprint.Chapters.MainInequality}
{include 0 GRHBlueprint.Chapters.ShortAndEnough}
{include 0 GRHBlueprint.Chapters.UpperBound}
{include 0 GRHBlueprint.Chapters.Spanning}
{include 0 GRHBlueprint.Chapters.LongForms}
{include 0 GRHBlueprint.Chapters.LowerBound}
{include 0 GRHBlueprint.Chapters.AdmissibleData}
{include 0 GRHBlueprint.Chapters.PrimeSums}
{include 0 GRHBlueprint.Chapters.PrimeRemainders}
{include 0 GRHBlueprint.Chapters.TwistedLattice}
{include 0 GRHBlueprint.Chapters.LatticeFoundations}

{blueprint_graph}
{blueprint_summary}
