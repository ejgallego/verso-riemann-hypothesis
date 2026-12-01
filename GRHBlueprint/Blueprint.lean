import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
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

#doc (Manual) "The Generalized Riemann Hypothesis" =>

*Executive overview*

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

The analytic problem is to bound a {bpref "prime_remainder"}[weighted prime remainder]
$`R_q(x)` from above. The notation suppresses the prime $`d` used in the weights.
The proof encodes prime sums in automorphic forms. The upper estimates bound the sizes of
lifted source images and the logarithmic index of those images. The target lattice gives a
lower bound on logarithmic squared covolume plus twice the index for the same family.

* {bpref "short_span"}[Theorem A(a)] gives integral source generators with short lifted images.
  {bpref "covolume_le_of_norm_sq_at_le"}[Hadamard’s inequality] turns these length bounds into
  an upper bound $`V` on the logarithm of the squared covolume of independent images.
  {bpref "short_index"}[Theorem A(b)] bounds their logarithmic index by $`\delta`, accounting for the loss
  at the finite primes.
* {bpref "enough_forms"}[Theorem B] finds a small set of translates whose images span almost
  all of a target of positive dimension $`d_T`. They supply $`n` independent forms with
  $`(1-4/b^2)d_T\le n\le d_T`. At the chosen scale this gives $`n\ge d_T/2`. This is where the
  {bpref "good_poincare_spread"}[second-moment estimate for the Poincaré map] enters.
* {bpref "long_forms"}[Theorem C] bounds $`V+2\delta` from below for that same family.
  Completing it to a basis and comparing {bpref "chain_determinant"}[determinants of twisted lifts]
  gives the lower bound. The factor two comes from the two slots of the Gram matrix.

Write $`M` for the {bpref "main_amount"}[main amount], $`R` for the
{bpref "total_remainder"}[total remainder of the admissible data], and $`m` for the number of
lifts. The comparison includes nonnegative error allowances $`E_C` on the lower side and
$`E_{AB}` on the upper side.

$$`M-E_C\ \le\ \frac{V+2\delta}{d_T}\ \le\ M-\frac{n}{d_T}\,mR+E_{AB}.`

On the upper side, $`n\le d_T` lets us replace $`n/d_T` by $`1` on the
{bpref "main_amount_nonneg"}[nonnegative main amount] and its size allowance.
The coefficient $`n/d_T` stays on the signed remainder. Cancelling $`M` gives
$`(n/d_T)mR\le E_C+E_{AB}`. Since $`n/d_T\ge1/2` and the allowances are nonnegative,
$`mR\le 2(E_C+E_{AB})`. Bounding this sum gives the {bpref "main_inequality"}[main inequality]
$`mR\le f a(\log b)^5`. Here $`f` counts the infinite places, $`b` is a place weight and
$`a=xb` is the long order.

The {bpref "total_remainder_eq"}[prime-sum identity] expresses $`R` in terms of the analytic
remainders at two cut-offs. Choosing {bpref "eventually_exists_data"}[admissible data at large scales]
then gives the {bpref "one_sided_bound"}[one-sided bound]. For a character modulo $`N`, take
$`q=18480N`. For every prime $`d\equiv q/2-1\pmod q` and every $`\varepsilon>0`,
$`R_q(x)\le(128\varphi(q)+32)x^{-1/2+\varepsilon}` for all sufficiently large real $`x`.
At fixed modulus the threshold may depend on $`d` and $`\varepsilon`.
The {bpref "one_sided_criterion"}[nonvanishing criterion] uses the bounds across this class to prove nonvanishing for the induced character away from
$`s=1`. Factoring off the extra Euler factors gives nonvanishing for the original character.
At $`s=1` Dirichlet’s theorem handles nonprincipal characters.

*Trust & Axiom Footprint*

The [public propositions](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/Statements.lean)
give the quantifiers and pole exceptions. The
[five public theorems](https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/src/Main.lean)
are checked against the pinned Lean development. Across the 116 declarations shown here,
the dependency checks find zero uses of `sorry` and exactly three axioms,
`propext`, `Classical.choice`, and `Quot.sound`.

*Reading roadmap*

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
