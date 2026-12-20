import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Statements
import Main

/-
The bound and criterion lead with reviewed Verso statements. The other
statements use their declaration’s docstring, except for the undocumented
`half_plane_statement`, written from `Statements.lean`. Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstrings of `New/Reduction/OneSidedBound.lean`
and `New/Reduction/Zeros/Criterion.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Informal

#doc (Manual) "The one-sided bound and nonvanishing" =>

The {bpref "grh_half_plane"}[half-plane theorem] follows from an upper bound on a weighted prime
remainder. Fix a positive multiple $`q_0` of $`18480` and a prime $`d` with
$`d\equiv q_0/2-1\pmod{q_0}`. At an integer $`x`, {bpref "main_inequality"}[the main inequality]
applied to {bpref "admissible_data"}[admissible data] bounds one term. The
{bpref "prime_remainder_cutoff"}[logarithmic decay estimate at the larger cut-off] $`x_1` bounds the
other terms. The resulting {bpref "integer_bound"}[bound at integers] extends to
{bpref "one_sided_bound"}[a bound at real arguments]
$`R_{q_0}(y)\le(128\,\varphi(q_0)+32)y^{-1/2+\varepsilon}` for every $`\varepsilon>0` and all
sufficiently large real $`y`. This holds for every prime in the class. At fixed modulus
the threshold may depend on $`d` and $`\varepsilon`.

For a character modulo $`N`, take $`q_0=18480N`. Apply the
{bpref "one_sided_criterion"}[one-sided criterion] to the character induced to this modulus
and pass back to the original character. This gives nonvanishing in $`\operatorname{Re}s>1/2`
away from $`s=1`. At that point Dirichlet’s theorem gives nonvanishing for nonprincipal
characters. The point is excluded for the principal character.

Throughout, the {bpref "prime_remainder"}[prime remainder] is
$$`R_q(x) = \sum_{1 \le n \le x} \lambda(n)\left(\frac{1}{n} - \frac{1}{x}\right) - \frac{\log x}{\varphi(q)} - c_q,`
where $`\lambda(n) = \Lambda(n)\,(1 - (n/d))` for $`n \equiv 1 \pmod q` and $`0` otherwise,
$`(\cdot/d)` is the Legendre symbol, and, for odd $`d` prime to $`q`, $`c_q` is the constant with
$`R_q(x) \to 0` (in the source, $`c_q = \operatorname{Re} G_q(1)` for an explicit mean $`G_q` of
logarithmic derivatives). The remainder $`R_q`, the weights $`\lambda` and the constant $`c_q` also
depend on the fixed prime $`d`.

The criterion requires the eventual remainder bound at every prime $`d` in a class
$`d\equiv d_0\pmod{q_0}`. Here $`8\mid q_0`, $`d_0\equiv 7\pmod 8` and $`\gcd(d_0,q_0)=1`. At each such
prime the bound may have its own constant and threshold.

:::lemma_ "remainder_at_data" (lean := "New.Data.primeRemainder_le") (leanDocstring := "New.Data.primeRemainder_le") (uses := "admissible_data, prime_remainder") (parent := "analytic_reduction")
:::

:::proof "remainder_at_data" (uses := "total_remainder, total_remainder_eq, main_inequality")
The algebraic estimate controls the signed prime-sum error from above.
The {bpref "total_remainder_eq"}[total-remainder identity] isolates the
analytic remainder $`R_{q_0}(x)` as
$$`R_{q_0}(x)=\frac{R}{a\#\Phi_b}+R_{q_0}(x_1)
             -\frac{\#\Phi_a}{\#\Phi_b}\,R_1(x_1),`
where $`R` is the total remainder. Divide {bpref "main_inequality"}[the main inequality]
by the positive number $`m a\#\Phi_b` to bound the first term.
The place count $`f=\varphi(q_0)\#\Phi_a` and the bound
$`\#\Phi_a/\#\Phi_b\le\log b` bound that term by
$`\varphi(q_0)(\log b)^6/m`. Bound the two corrections at $`x_1`
by their absolute values. The upper estimate for $`R` thus transfers to
an upper estimate for $`R_{q_0}(x)`, the direction the nonvanishing criterion requires.
For the data chosen in the {bpref "integer_bound"}[integer bound],
$`m\ge\sqrt{x}` and $`\log b\le 2x^\varepsilon`, so the algebraic term is at most
$`64\varphi(q_0)x^{-1/2+6\varepsilon}`, a power saving for $`0<\varepsilon<1/100`.
:::

:::lemma_ "prime_remainder_cutoff" (lean := "TauCeti.eventually_abs_le_rpow_of_log_rpow_decay") (leanDocstring := "TauCeti.eventually_abs_le_rpow_of_log_rpow_decay") (parent := "analytic_reduction")
:::

:::proof "prime_remainder_cutoff"
Suppose $`B` is a natural number and $`|f(y)|\le (\log y)^{-B}` for all sufficiently large $`y`.
For large $`x`, every $`y>0` with $`\log y\ge x^\delta-1` exceeds the threshold for that bound.
Since $`\delta>0`, we also have $`x^{\delta/2}\ge 2`, so
$`\log y\ge x^{\delta/2}`. Taking the $`-B` power and using the assumed bound gives
$`|f(y)|\le x^{-\delta B/2}\le x^r` when $`-\delta B/2\le r`.
:::

:::lemma_ "eventually_exists_data_scales" (lean := "TauCeti.eventually_le_rpow_natCast_of_two_cutoffs") (leanDocstring := "TauCeti.eventually_le_rpow_natCast_of_two_cutoffs") (parent := "analytic_reduction")
:::

:::proof "eventually_exists_data_scales" (uses := "prime_remainder_cutoff")
For each sufficiently large integer $`x`, take the second cut-off $`y`, logarithmic scale
$`L`, and lift count $`m` from the hypothesis. Apply the
{bpref "prime_remainder_cutoff"}[decay estimate] to both remainders with
$`\delta=\varepsilon/6`. The inequality $`24\le\varepsilon B` gives an error at most $`x^{-2}`
for each. Now $`L\le x^\varepsilon+1\le2x^\varepsilon` and $`m\ge\sqrt x`.
In the assumed two-cut-off inequality, $`C` is the coefficient of $`L^6/m`. The main term
therefore contributes at most $`64 C x^{-1/2+6\varepsilon}`, and the two errors
together contribute at most $`3x^{-1/2+6\varepsilon}`.
:::

:::lemma_ "integer_bound" (lean := "New.eventually_primeRemainder_natCast_le") (leanDocstring := "New.eventually_primeRemainder_natCast_le") (uses := "prime_remainder") (parent := "analytic_reduction")
:::

:::proof "integer_bound" (uses := "admissible_data, remainder_at_data, eventually_exists_data_scales, eventually_exists_data, prime_remainder_decay")
Choose an integer $`B\ge24/\varepsilon`. Apply the {bpref "prime_remainder_decay"}[prime number theorem]
at moduli $`q_0` and $`1`, with $`\log y` as the argument of its exponential cut-off.
At each sufficiently large integer $`x`, the {bpref "eventually_exists_data"}[admissible-data theorem]
supplies the inputs to the {bpref "eventually_exists_data_scales"}[two-cut-off estimate],
including $`\log b\le 2x^\varepsilon` and $`m\ge\sqrt x`. The first term in the
{bpref "remainder_at_data"}[remainder bound at these data] is at most $`64\,\varphi(q_0)x^{-1/2+6\varepsilon}`.
The {bpref "prime_remainder_cutoff"}[estimate at the cut-off] bounds the absolute values of the
two remainders at $`x_1` by $`x^{-2}`. Their contributions
are at most $`x^{-2}+2x^{\varepsilon-2}`, which is bounded by $`3x^{-1/2+6\varepsilon}` for $`x\ge1`.
:::

{grh_figure "remainder-exponents"}

:::theorem "one_sided_bound" (lean := "New.eventually_primeRemainder_le_mul_rpow") (leanDocstring := "New.eventually_primeRemainder_le_mul_rpow") (uses := "prime_remainder") (parent := "analytic_reduction")
Let $`q_0` be a positive multiple of $`18480`, let $`d` be a prime with
$`d\equiv q_0/2-1\pmod{q_0}`, and let $`\varepsilon>0`. For a positive modulus
$`q` coprime to $`d`, set $`\lambda_q(n)=\Lambda(n)(1-(n/d))` when
$`n\equiv 1\pmod q` and $`\lambda_q(n)=0` otherwise. Here $`\Lambda` is the
von Mangoldt function and $`(n/d)` is the Legendre symbol.

For real $`y>0` define the signed prime remainder by
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`
Here $`\varphi` is Euler’s totient and $`c_q(d)` is the constant for which
$`R_q(y)\to0` as $`y\to\infty`. Both $`\lambda_q` and $`R_q` depend on $`d`.

For $`q=q_0` and all sufficiently large real $`y`,
$$`R_{q_0}(y)\le (128\varphi(q_0)+32)y^{-1/2+\varepsilon}.`
:::

:::proof "one_sided_bound" (uses := "integer_bound, prime_remainder_variation")
It suffices to prove the bound with $`6\delta` in place of $`\varepsilon`, for some
$`0 < \delta < 1/100` with $`6\delta \le \varepsilon`. For real $`y \ge 2`, the
{bpref "prime_remainder_variation"}[remainder variation bound] gives
$`R(y) \le R(\lfloor y \rfloor) + 26/y`. Apply {bpref "integer_bound"}[the integer bound] with $`C = 64\,\varphi(q_0) + 3`
and $`t = -1/2 + 6\delta`. Use $`\lfloor y\rfloor^t\le 2y^t` and $`y^{-1}\le y^t` to obtain
$`R(y)\le(2C+26)y^t=(128\,\varphi(q_0)+32)y^{-1/2+6\delta}`. The slack $`6\delta\le\varepsilon` gives
the stated exponent for large real $`y`.
:::

:::theorem "one_sided_criterion" (lean := "New.LFunction_ne_zero_of_primeRemainder_le") (leanDocstring := "New.LFunction_ne_zero_of_primeRemainder_le") (uses := "prime_remainder") (parent := "analytic_reduction")
Let $`q_0` be a positive multiple of $`8`. Fix a natural number $`d_0` coprime
to $`q_0` with $`d_0\equiv 7\pmod 8`, and let $`\beta>1/2` be real.
For each prime $`d\equiv d_0\pmod{q_0}` set $`q=q_0`. Let
$`\lambda_q(n)=\Lambda(n)(1-(n/d))` when $`n\equiv 1\pmod q`
and $`\lambda_q(n)=0` otherwise. Here $`\Lambda` is the von Mangoldt function
and $`(n/d)` is the Legendre symbol.

For real $`y>0` write
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`
Here $`\varphi` is Euler’s totient and $`c_q(d)` is the constant for which
$`R_q(y)\to0` as $`y\to\infty`. Both $`\lambda_q` and $`R_q` depend on $`d`.

Suppose that for each such prime $`d` there is a real $`A` with
$`R_{q_0}(y)\le A y^{\beta-1}` for all sufficiently large real $`y`.
Both $`A` and the threshold for $`y` may depend on $`d`. Then for every Dirichlet
character $`\psi` modulo $`q_0` and every $`\rho\in\mathbb C` with
$`\operatorname{Re}\rho>\beta` and $`\rho\ne 1`, we have $`L(\rho,\psi)\ne0`.
:::

:::proof "one_sided_criterion" (uses := "zero_orders_eq, quadratic_twist_choice")
The Laplace transform of the remainder for the nonnegative quadratic weights
compares zero orders before and after twisting. Choose a prime whose twisted
orders vanish near the target and use the one-sided bound to make the
difference vanish there too.

{bpref "quadratic_twist_choice"}[Choose the prime] $`d` so that every twisted
factor is zero-free in $`\operatorname{Re}s\ge\beta` and
$`|\operatorname{Im}s|\le|\operatorname{Im}\rho|`. Write $`U` and $`W` for the
total zero orders of the untwisted and twisted entire factors. The weights on
the class $`1` modulo $`q_0` are $`\Lambda(n)(1-(n/d))\ge0`, and the residue
away from $`1` is $`(U-W)/(\varphi(q_0)s(1-s))`. On the real interval
$`(\beta,1)`, $`W=0` and the denominator is positive, which gives the real
sign condition in the {bpref "zero_orders_eq"}[equality-of-orders theorem].
At real points $`s\ge 1` both totals vanish by nonvanishing of the entire
factors there. Landau's theorem and the assumed upper bound give
$`U(\rho)=W(\rho)`. The choice of $`d` gives $`W(\rho)=0`, hence $`U(\rho)=0`.
Every order in the untwisted sum is nonnegative, so the factor for $`\psi`
is nonzero. Since $`\rho\ne1`, this gives nonvanishing of $`L(\rho,\psi)`.
:::

:::definition "half_plane_statement" (lean := "DirichletLNonvanishingRightOfHalf") (parent := "public_conclusions")
*Nonvanishing to the right of one half.* For every $`N \ge 1`, every Dirichlet character $`\chi`
modulo $`N` and every complex $`s` with $`\operatorname{Re} s > 1/2`, if $`\chi \ne 1` or
$`s \ne 1` then $`L(s, \chi) \ne 0`.
:::

:::theorem "grh_half_plane" (lean := "New.grh") (leanDocstring := "New.grh") (uses := "half_plane_statement") (parent := "public_conclusions")
:::

:::proof "grh_half_plane" (uses := "prime_remainder, one_sided_bound, one_sided_criterion")
The lift and lattice estimates bound the signed prime-sum error. The cut-off
estimates turn this into the remainder upper bound used to prove nonvanishing.
For $`\rho\ne 1` and a character
$`\chi` modulo $`q`, apply {bpref "one_sided_criterion"}[the one-sided criterion]
after inducing $`\chi` to $`q_0=18480q`.

The admissible data require $`18480=2^4\cdot3\cdot5\cdot7\cdot11` to divide
$`q_0`. With the chosen class $`d\equiv q_0/2-1\pmod{q_0}`, these factors make
every prime below $`13` split in $`\mathbb Q(\sqrt{-d})`, as used in the
divisibility estimates at nonsplit primes. The factor $`2^4` also makes
$`q_0/2` a multiple of $`8`. Thus $`d_0=q_0/2-1` is $`7` modulo $`8` and
is coprime to $`q_0=2(d_0+1)`, since it is odd and coprime to $`d_0+1`.

Choose $`1/2<\beta<\operatorname{Re}\rho`. {bpref "one_sided_bound"}[The one-sided bound]
with $`\varepsilon=\beta-1/2` gives the required exponent $`\beta-1` for every
prime in this class. The induced $`L`-function is the original one times
finitely many Euler factors $`1-\chi(p)p^{-s}`, so nonvanishing descends to
$`L(\rho,\chi)`. At $`\rho=1` the character is nonprincipal and Dirichlet's
theorem applies.
:::

The {bpref "dirichlet_reflection"}[reflection step] uses the
{bpref "half_plane_statement"}[half-plane assertion] to place the zeros in the critical strip on the critical line.
