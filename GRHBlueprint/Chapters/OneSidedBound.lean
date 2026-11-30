import Verso
import VersoManual
import VersoBlueprint
import Statements
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`), except `half_plane_statement`: its declaration has no
docstring, so its prose is consumer prose written from the formula in
`Statements.lean`. Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstrings of `New/Reduction/OneSidedBound.lean`
and `New/Reduction/Zeros/Criterion.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Informal

#doc (Manual) "The one-sided bound and nonvanishing" =>

For admissible data at an integer $`x`, the main inequality and the prime number theorem at a much
larger cut-off $`x_1` give the bound $`R_{q_0}(x) \le x^{-1/2 + \varepsilon}` for large $`x`; the
one-sided criterion turns it into the nonvanishing of all Dirichlet $`L`-functions in
$`\operatorname{Re} s > 1/2`, with the principal character excepted at its pole $`s = 1`.

Throughout, the remainder is
$$`R_q(x) = \sum_{1 \le n \le x} \lambda(n)\left(\frac{1}{n} - \frac{1}{x}\right) - \frac{\log x}{\varphi(q)} - c_q,`
where $`\lambda(n) = \Lambda(n)\,(1 - (n/d))` for $`n \equiv 1 \pmod q` and $`0` otherwise,
$`(\cdot/d)` is the Legendre symbol, and, for odd $`d` prime to $`q`, $`c_q` is the constant with
$`R_q(x) \to 0` (in the source, $`c_q = \operatorname{Re} G_q(1)` for an explicit mean $`G_q` of
logarithmic derivatives). The remainder $`R_q`, the weights $`\lambda` and the constant $`c_q` also
depend on the fixed prime $`d`.

The criterion concerns only the remainders, for all primes $`d` of a class, and not the real zeros
of the $`L(s, \psi)`: an eventual bound $`R_q(x) \le x^{\beta - 1}` for all $`d` of a suitable class
excludes zeros $`s \ne 1` of the $`L(s, \psi)`, $`\psi` modulo $`q`, in $`\operatorname{Re} s > \beta`.

:::lemma_ "remainder_at_data" (lean := "New.Data.primeRemainder_le") (leanDocstring := "New.Data.primeRemainder_le") (uses := "admissible_data")
:::

:::proof "remainder_at_data" (uses := "main_inequality")
Write $`R_{q_0}(x)` through the total remainder, divide the main inequality by $`m a \#\Phi_b`, and
use $`f = \varphi(q_0) \#\Phi_a` and $`\#\Phi_a \le \#\Phi_b \log b`, where $`\Phi_a` and $`\Phi_b`
are the $`a`-places and the $`b`-places.
:::

:::lemma_ "integer_bound" (lean := "New.eventually_primeRemainder_natCast_le") (leanDocstring := "New.eventually_primeRemainder_natCast_le")
:::

:::proof "integer_bound" (uses := "admissible_data, remainder_at_data")
Choose admissible data at $`x`. Insert the scales of the data and the bounds at $`x_1` into the
bound at the data; each of the three terms is at most a multiple of $`x^{-1/2 + 6\varepsilon}`.
:::

:::theorem "one_sided_bound" (lean := "New.eventually_primeRemainder_le_mul_rpow") (leanDocstring := "New.eventually_primeRemainder_le_mul_rpow")
:::

:::proof "one_sided_bound" (uses := "integer_bound")
It suffices to prove the bound with $`6\delta` in place of $`\varepsilon`, for some
$`0 < \delta < 1/100` with $`6\delta \le \varepsilon`. For real $`y \ge 2` the floor costs little:
$`R(y) \le R(\lfloor y \rfloor) + 26/y`. With $`C = 64\,\varphi(q_0) + 3` and
$`t = -1/2 + 6\delta`, the bound at integers then gives
$`R(y) \le (2C + 26)\,y^t = (128\,\varphi(q_0) + 32)\,y^{-1/2 + 6\delta}`.
:::

:::theorem "one_sided_criterion" (lean := "New.LFunction_ne_zero_of_primeRemainder_le") (leanDocstring := "New.LFunction_ne_zero_of_primeRemainder_le")
:::

:::proof "one_sided_criterion"
Choose $`d` with no twisted zero in $`\beta \le \operatorname{Re} s`,
$`|\operatorname{Im} s| \le |\operatorname{Im} \rho|`. For each character $`\chi` modulo $`q_0`
let $`E_\chi = L(\cdot, \chi)` if $`\chi` is nonprincipal, and the entire continuation of
$`(s - 1) L(s, \chi)` if $`\chi` is principal, and set
$`n(s) = \sum_\chi \operatorname{ord}_s E_\chi`. In the selected region, for
$`\operatorname{Re} s > \beta` and $`s \ne 1`, the transform of $`v \mapsto R_{q_0}(e^v)` has
residue $`r(s) = n(s) / (\varphi(q_0)\, s (1 - s))`; at $`s = 1` it is regular, with residue $`0`.
For real $`x > \beta` we have $`\operatorname{Re} r(x) \ge 0`, using that there are no zeros at
$`x \ge 1`. With the assumed bound on the remainder, Landau's lemma gives $`r(\rho) = 0`. Since
$`\rho \ne 1` and $`\operatorname{Re} \rho > \beta > 1/2`, this means $`n(\rho) = 0`; the
orders are nonnegative, so $`E_\psi(\rho) \ne 0` and hence $`L(\rho, \psi) \ne 0`.
:::

:::definition "half_plane_statement" (lean := "DirichletLNonvanishingRightOfHalf")
*Nonvanishing to the right of one half.* For every $`N \ge 1`, every Dirichlet character $`\chi`
modulo $`N` and every complex $`s` with $`\operatorname{Re} s > 1/2`, if $`\chi \ne 1` or
$`s \ne 1` then $`L(s, \chi) \ne 0`.
:::

:::theorem "grh_half_plane" (lean := "New.grh") (leanDocstring := "New.grh") (uses := "half_plane_statement")
:::

:::proof "grh_half_plane" (uses := "one_sided_bound, one_sided_criterion")
Apply the one-sided criterion to the character modulo $`q_0 = 18480 q` induced by $`\chi`, with
$`d_0 = q_0/2 - 1 = 9240 q - 1` and an exponent $`\beta` between $`1/2` and
$`\operatorname{Re} \rho`. The number $`d_0` is odd and $`q_0 = 2(d_0 + 1)`, and the one-sided bound
is the hypothesis of the criterion. Inducing multiplies $`L(s, \chi)` by finitely many factors
$`1 - \chi(p) p^{-s}`. The case $`\rho = 1` is Dirichlet's theorem.
:::
