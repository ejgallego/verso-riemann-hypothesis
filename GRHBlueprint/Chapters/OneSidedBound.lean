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

For admissible data at an integer $`x`, the main inequality and the prime number theorem at
the larger cut-off $`x_1` give an eventual upper bound at integers. Passing to real arguments
gives $`R_{q_0}(y)\le(128\,\varphi(q_0)+32)y^{-1/2+\varepsilon}` for every $`\varepsilon>0` and all
sufficiently large $`y`. The one-sided criterion gives nonvanishing of Dirichlet $`L`-functions in
$`\operatorname{Re}s>1/2`, with the principal character excepted at its pole $`s=1`.

Throughout, the remainder is
$$`R_q(x) = \sum_{1 \le n \le x} \lambda(n)\left(\frac{1}{n} - \frac{1}{x}\right) - \frac{\log x}{\varphi(q)} - c_q,`
where $`\lambda(n) = \Lambda(n)\,(1 - (n/d))` for $`n \equiv 1 \pmod q` and $`0` otherwise,
$`(\cdot/d)` is the Legendre symbol, and, for odd $`d` prime to $`q`, $`c_q` is the constant with
$`R_q(x) \to 0` (in the source, $`c_q = \operatorname{Re} G_q(1)` for an explicit mean $`G_q` of
logarithmic derivatives). The remainder $`R_q`, the weights $`\lambda` and the constant $`c_q` also
depend on the fixed prime $`d`.

The criterion requires the eventual remainder bound at every prime $`d` in a class
$`d\equiv d_0\pmod{q_0}`. Here $`8\mid q_0`, $`d_0\equiv 7\pmod 8` and $`\gcd(d_0,q_0)=1`. At each such
prime the bound may have its own constant and threshold.

:::lemma_ "remainder_at_data" (lean := "New.Data.primeRemainder_le") (leanDocstring := "New.Data.primeRemainder_le") (uses := "admissible_data, prime_remainder")
:::

:::proof "remainder_at_data" (uses := "total_remainder, total_remainder_eq, main_inequality")
Solve the total-remainder identity for $`R_{q_0}(x)`. The two corrections are
$`R_{q_0}(x_1)` and $`-\#\Phi_a\,R_1(x_1)/\#\Phi_b`. Divide the main inequality by
$`m a\#\Phi_b` to bound the remaining term. Use $`f=\varphi(q_0)\#\Phi_a` and
$`\#\Phi_a/\#\Phi_b\le\log b` for the coefficients and take absolute values of the two
remainders at $`x_1`.
:::

:::lemma_ "eventually_exists_data_scales" (lean := "New.eventually_exists_data_scales") (leanDocstring := "New.eventually_exists_data_scales") (uses := "admissible_data")
:::

:::proof "eventually_exists_data_scales" (uses := "eventually_exists_data")
Use the lower bound on $`m` and the equality of the real scale with the natural cut-off.
For large $`x` the additive constants in $`\log b\le x^\varepsilon+1` and
$`\log x_1\ge x^{\varepsilon/6}-1` are absorbed by the relaxed bounds.
:::

:::lemma_ "prime_remainder_cutoff" (lean := "New.eventually_abs_primeRemainder_exp_le") (leanDocstring := "New.eventually_abs_primeRemainder_exp_le") (uses := "prime_remainder")
:::

:::proof "prime_remainder_cutoff" (uses := "prime_remainder_decay")
Apply the decay theorem with an integer $`B\ge24/\varepsilon` at the two moduli $`q_0` and $`1`.
For large $`x` the condition $`\ell\ge x^{\varepsilon/12}` puts both estimates in force and
gives $`\ell^{-B}\le x^{-2}`.
:::

:::lemma_ "integer_bound" (lean := "New.eventually_primeRemainder_natCast_le") (leanDocstring := "New.eventually_primeRemainder_natCast_le") (uses := "prime_remainder")
:::

:::proof "integer_bound" (uses := "admissible_data, remainder_at_data, eventually_exists_data_scales, prime_remainder_cutoff")
At a large integer $`x` choose data with $`\log b\le 2x^\varepsilon` and $`m\ge\sqrt x`. The first term
in the remainder bound is at most $`64\,\varphi(q_0)x^{-1/2+6\varepsilon}`.
The two remainders at $`x_1` have absolute values at most $`x^{-2}`. Their contributions
are at most $`x^{-2}+2x^{\varepsilon-2}`, which is bounded by $`3x^{-1/2+6\varepsilon}` for $`x\ge1`.
:::

:::theorem "one_sided_bound" (lean := "New.eventually_primeRemainder_le_mul_rpow") (leanDocstring := "New.eventually_primeRemainder_le_mul_rpow") (uses := "prime_remainder")
:::

:::proof "one_sided_bound" (uses := "integer_bound, prime_remainder_variation")
It suffices to prove the bound with $`6\delta` in place of $`\varepsilon`, for some
$`0 < \delta < 1/100` with $`6\delta \le \varepsilon`. For real $`y \ge 2`, the remainder variation bound gives
$`R(y) \le R(\lfloor y \rfloor) + 26/y`. With $`C = 64\,\varphi(q_0) + 3` and
$`t = -1/2 + 6\delta`, use $`\lfloor y\rfloor^t\le 2y^t` and $`y^{-1}\le y^t` to obtain
$`R(y)\le(2C+26)y^t=(128\,\varphi(q_0)+32)y^{-1/2+6\delta}`. The slack $`6\delta\le\varepsilon` gives
the stated exponent for large real $`y`.
:::

:::theorem "one_sided_criterion" (lean := "New.LFunction_ne_zero_of_primeRemainder_le") (leanDocstring := "New.LFunction_ne_zero_of_primeRemainder_le") (uses := "prime_remainder")
:::

:::proof "one_sided_criterion" (uses := "zero_orders_eq, quadratic_twist_choice")
Choose a prime $`d` whose quadratic twists have no zeros in
$`\beta\le\operatorname{Re}s` and $`|\operatorname{Im}s|\le|\operatorname{Im}\rho|`.
The twisted total order is zero on $`(\beta,1)`, so the real comparison required by the
equality-of-orders theorem holds. The one-sided bound at this prime gives equality
of the twisted and untwisted totals at $`\rho`. The twisted total is zero there as well.
All orders are nonnegative, so the entire factor of $`\psi` is nonzero at $`\rho`.
Since $`\rho\ne1`, the original $`L`-function is nonzero there.
:::

:::definition "half_plane_statement" (lean := "DirichletLNonvanishingRightOfHalf")
*Nonvanishing to the right of one half.* For every $`N \ge 1`, every Dirichlet character $`\chi`
modulo $`N` and every complex $`s` with $`\operatorname{Re} s > 1/2`, if $`\chi \ne 1` or
$`s \ne 1` then $`L(s, \chi) \ne 0`.
:::

:::theorem "grh_half_plane" (lean := "New.grh") (leanDocstring := "New.grh") (uses := "half_plane_statement")
:::

:::proof "grh_half_plane" (uses := "prime_remainder, one_sided_bound, one_sided_criterion")
For $`\rho\ne1`, apply the criterion to the character modulo $`q_0=18480q` induced by $`\chi`.
Take $`d_0=q_0/2-1`, which is $`7` modulo $`8` and prime to $`q_0=2(d_0+1)`, and choose
$`1/2<\beta<\operatorname{Re}\rho`. The one-sided bound with $`\varepsilon=\beta-1/2` gives the
criterion hypothesis at every prime of this class. The induced $`L`-function is the original
one times finitely many Euler factors $`1-\chi(p)p^{-s}`, so nonvanishing descends to
$`L(\rho,\chi)`. At $`\rho=1` the character is nonprincipal and Dirichlet’s theorem applies.
:::
