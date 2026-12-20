import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main
import New.Reduction.Zeros.Criterion
import New.Reduction.Zeros.PrimeNumberTheorem
import Lib.Analytic.Landau
import Lib.Analytic.QuadraticTwist
import Lib.Analytic.PrimeNumberTheorem.Tauberian

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Weighted prime remainders and their poles" =>
%%%
htmlSplit := .never
%%%

Fix a modulus $`q` and an odd prime $`d` prime to $`q`. The
{bpref "lambda_k_residue_class"}[weights] $`\lambda(n)` select prime powers in the class $`1` modulo
$`q` and vanish on those with Legendre symbol $`1`. The {bpref "prime_remainder"}[remainder]
$`R_q(y)` is the smoothed sum of these weights after subtracting the logarithmic main term
and the constant. It is the error that appears at two cut-offs in the
{bpref "total_remainder_eq"}[total remainder formula].

Write $`E_\psi(s)` for the entire Dirichlet $`L`-function of $`\psi`, obtained by multiplying by
$`s-1` for the principal character. Write $`\psi\chi_K` for the quadratic twist by the Legendre
symbol modulo $`d`. The {bpref "integral_prime_remainder"}[Laplace transform of the remainder]
converges for $`\operatorname{Re}s>1` and is expressed through a
{bpref "log_deriv_mean"}[mean of logarithmic derivatives] $`G_q`.
The residues of that transform compare zero multiplicities for the
{bpref "one_sided_criterion"}[one-sided criterion].
Bounds on the transform give the decay needed at the larger cut-off.

# The smoothed remainder

:::definition "lambda_k_residue_class" (lean := "New.lambdaKResidueClass") (leanDocstring := "New.lambdaKResidueClass") (parent := "analytic_reduction")
:::

:::definition "log_deriv_mean" (lean := "New.logDerivMean") (leanDocstring := "New.logDerivMean") (parent := "analytic_reduction")
:::

:::definition "prime_remainder" (lean := "New.primeRemainder") (leanDocstring := "New.primeRemainder") (uses := "log_deriv_mean, lambda_k_residue_class") (parent := "analytic_reduction")
:::

:::lemma_ "prime_remainder_window" (lean := "New.primeRemainder_eq_sum") (leanDocstring := "New.primeRemainder_eq_sum") (uses := "lambda_k_residue_class, log_deriv_mean, prime_remainder") (parent := "analytic_reduction")
Let $`q` be a positive modulus and $`d` a prime. For a positive integer
$`A` and a real cut-off $`0<y\le A` the signed remainder satisfies
$$`\begin{aligned}
R_q(y)&=\frac1A\sum_{1\le n\le A}\lambda_q(n)
\left(\frac An-\frac Ay\right)^+\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`
Here $`t^+=\max(t,0)`. All terms with $`n>y` vanish.

Let $`\chi_d(n)=(n/d)` be the Legendre symbol. For $`d=2` take
$`\chi_2(n)=1` for odd $`n` and $`0` for even $`n`.
Write $`\lambda_q(n)=\Lambda(n)(1-\chi_d(n))` for $`n\equiv1\pmod q`
and $`\lambda_q(n)=0` otherwise, where $`\Lambda` is the von Mangoldt
function. With Euler’s totient $`\varphi`, the signed remainder is
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`

For a Dirichlet character $`\chi` let $`E_\chi` be $`L(s,\chi)` for
nonprincipal $`\chi` and the entire continuation of $`(s-1)L(s,\chi)`
for principal $`\chi`. Write $`\psi\chi_d` for the quadratic twist of
$`\psi` at modulus $`qd`. Put $`D_\chi=E'_\chi/E_\chi`.
The centering constant is $`c_q(d)=\operatorname{Re}G_q(1)`, where
$$`\begin{aligned}
&\varphi(q)G_q(s)\\
&\quad=\sum_\psi\bigl(D_{\psi\chi_d}(s)-D_\psi(s)\bigr)-1
\end{aligned}`
and the sum runs over all characters $`\psi` modulo $`q`.
:::

:::proof "prime_remainder_window"
Use the positive part of the reciprocal difference to extend the sum to $`A`. Terms with
$`n>z` vanish. Pull the positive factor $`A` into the positive part to obtain the scaled formula.
:::

{grh_figure "cutoff-kernel"}

:::lemma_ "prime_remainder_series" (lean := "New.LSeriesHasSum_lambdaKResidueClass") (leanDocstring := "New.LSeriesHasSum_lambdaKResidueClass") (uses := "lambda_k_residue_class, log_deriv_mean") (parent := "analytic_reduction")
:::

:::proof "prime_remainder_series"
Expand the congruence condition by orthogonality of Dirichlet characters. The von Mangoldt
Dirichlet series of each character converges absolutely for $`\operatorname{Re}s>1` to the
negative logarithmic derivative. The average of their differences also converges absolutely.
Since $`d` is odd and coprime to $`q`, all the quadratic twists are nonprincipal. Removing the principal pole
from the untwisted factor leaves a contribution $`1/(s-1)` to the sum before averaging. With
the constant subtracted in $`G_q`, this gives the term $`s/(\varphi(q)(s-1))`.
:::

:::lemma_ "integral_prime_remainder" (lean := "New.integral_primeRemainder") (leanDocstring := "New.integral_primeRemainder") (uses := "log_deriv_mean, prime_remainder") (parent := "analytic_reduction")
Let $`q` be a positive modulus and $`d` an odd prime coprime to $`q`.
For every $`s\in\mathbb C` with $`\operatorname{Re}s>1`, the Laplace
transform of $`v\mapsto R_q(e^v)` at $`s-1` satisfies
$$`\begin{aligned}
&\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv\\
&\qquad=\frac{G_q(s)/s-c_q(d)}{s-1}.
\end{aligned}`

Let $`\chi_d(n)=(n/d)` be the Legendre symbol.
Write $`\lambda_q(n)=\Lambda(n)(1-\chi_d(n))` for $`n\equiv1\pmod q`
and $`\lambda_q(n)=0` otherwise, where $`\Lambda` is the von Mangoldt
function. With Euler’s totient $`\varphi`, the signed remainder is
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`

For a Dirichlet character $`\chi` let $`E_\chi` be $`L(s,\chi)` for
nonprincipal $`\chi` and the entire continuation of $`(s-1)L(s,\chi)`
for principal $`\chi`. Write $`\psi\chi_d` for the quadratic twist of
$`\psi` at modulus $`qd`. Put $`D_\chi=E'_\chi/E_\chi`.
The centering constant is $`c_q(d)=\operatorname{Re}G_q(1)`, where
$$`\begin{aligned}
&\varphi(q)G_q(s)\\
&\quad=\sum_\psi\bigl(D_{\psi\chi_d}(s)-D_\psi(s)\bigr)-1
\end{aligned}`
and the sum runs over all characters $`\psi` modulo $`q`.
:::

:::proof "integral_prime_remainder" (uses := "lambda_k_residue_class, prime_remainder_series")
Write the weighted sum as the Riesz sum with kernel $`(y/n-1)_+`, divided by $`y`. Its transform
after $`y=e^v` introduces the factor $`1/(s(s-1))` multiplying the Dirichlet series. The
{bpref "prime_remainder_series"}[absolutely convergent series] supplies both summability for the
transform and the value of the series. The transform of $`v/\varphi(q)` cancels the resulting
principal term, and the constant contributes $`-c_q/(s-1)`.
:::

# Poles and the one-sided criterion

A {bpref "polar_function"}[polar function] has a transform that continues meromorphically
with at most simple poles. Here their residues compare total orders of zeros before and
after quadratic twisting.

The continuation and the comparison of zero orders use only the Legendre symbol for an
odd prime $`d` coprime to $`q`. The interpretation via $`\mathbb Q(\sqrt{-d})` in the Lean
docstring applies when $`d\equiv 3\pmod 4`. The later choice of twist uses $`d\equiv 7\pmod 8`.

The logarithmic derivative detects a zero by its order of vanishing, which appears as the
residue of a simple pole. The weighted average therefore compares multiplicities even when
several characters have a zero at the same point.

{grh_figure "prime-remainders"}

:::definition "polar_function" (lean := "New.IsPolar") (leanDocstring := "New.IsPolar") (parent := "analytic_reduction")
:::

:::lemma_ "polar_prime_remainder" (lean := "New.isPolar_primeRemainder") (leanDocstring := "New.isPolar_primeRemainder") (uses := "prime_remainder, polar_function") (parent := "analytic_reduction")
Let $`q` be a positive modulus and $`d` any odd prime coprime to $`q`.
The transform
$$`\Phi_q(s)=\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv`
extends meromorphically to $`\operatorname{Re}s>0` with at most simple poles.
On $`\operatorname{Re}s>1` its value is
$$`\Phi_q(s)=\frac{G_q(s)/s-c_q(d)}{s-1}.`
The pole theorem starts the continuation on $`\operatorname{Re}s>2`, where
the integral converges absolutely. There is no pole at $`1`.

For $`\rho\ne1` with $`\operatorname{Re}\rho>0` the residue is
$$`\frac{\sum_\psi\bigl(\operatorname{ord}_\rho E_\psi-
\operatorname{ord}_\rho E_{\psi\chi_d}\bigr)}
{\varphi(q)\,\rho(1-\rho)}.`
Here $`\operatorname{ord}_\rho` denotes the order of vanishing at $`\rho`.
The sum runs over all Dirichlet characters $`\psi` modulo $`q`.
At a regular point the residue is zero.

Let $`\chi_d(n)=(n/d)` be the Legendre symbol.
Write $`\lambda_q(n)=\Lambda(n)(1-\chi_d(n))` for $`n\equiv1\pmod q`
and $`\lambda_q(n)=0` otherwise, where $`\Lambda` is the von Mangoldt
function. With Euler’s totient $`\varphi`, the signed remainder is
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`

For a Dirichlet character $`\chi` let $`E_\chi` be $`L(s,\chi)` for
nonprincipal $`\chi` and the entire continuation of $`(s-1)L(s,\chi)`
for principal $`\chi`. Write $`\psi\chi_d` for the quadratic twist of
$`\psi` at modulus $`qd`. Put $`D_\chi=E'_\chi/E_\chi`.
The centering constant is $`c_q(d)=\operatorname{Re}G_q(1)`, where
$$`\begin{aligned}
&\varphi(q)G_q(s)\\
&\quad=\sum_\psi\bigl(D_{\psi\chi_d}(s)-D_\psi(s)\bigr)-1
\end{aligned}`
and the sum runs over all characters $`\psi` modulo $`q`.
With this centering constant, $`R_q(y)\to0` as $`y\to\infty.`
:::

:::proof "polar_prime_remainder" (uses := "lambda_k_residue_class, log_deriv_mean, integral_prime_remainder")
Continue the transform using the quotient in the {bpref "integral_prime_remainder"}[transform formula].
For real $`s>1` the integral is real, so the numerator $`G_q(s)/s-\operatorname{Re}G_q(1)` is real
there. By continuity its value at $`1` is real as well. Its real part at $`1` vanishes by
definition, so the numerator vanishes there. Holomorphy of the numerator
at $`1` makes the singularity removable. At another point $`\rho` with
$`\operatorname{Re}\rho>0`, the residue of the logarithmic derivative of an entire factor is
its order of vanishing. Taking the difference of the orders and dividing by the remaining
factors gives the residue in the statement.
:::

:::lemma_ "landau_residue_vanishes" (lean := "New.IsPolar.landau") (leanDocstring := "New.IsPolar.landau") (uses := "polar_function") (parent := "analytic_reduction")
:::

:::proof "landau_residue_vanishes"
The one-sided bound makes $`A e^{\beta v}-E(v)e^v` nonnegative for all large $`v`.
Its Laplace transform differs from the negative of the original transform by
$`A/(s-\beta)`, which is holomorphic on $`\operatorname{Re}s>\beta`.

Landau's theorem for an eventually nonnegative integrand forces a real singularity
at the abscissa of convergence if that abscissa lies above $`\beta`. The transform
is holomorphic to the right of that abscissa. Thus any pole in the half-plane
would force a real pole at the abscissa. The nonnegative tail bounds the transform
from below as the real variable approaches that pole from the right, so the
residue at the simple pole is positive. The original transform would have a
negative residue at that pole, contrary to the prescribed real-axis sign. Its continuation
is therefore holomorphic throughout $`\operatorname{Re}s>\beta`, and its residues there vanish.

For Landau's lemma and the exponential comparison, see Montgomery and Vaughan,
*Multiplicative Number Theory I*, Section 15.1.
:::

:::theorem "zero_orders_eq" (lean := "New.sum_entireL_orders_eq_twisted_of_primeRemainder_le") (leanDocstring := "New.sum_entireL_orders_eq_twisted_of_primeRemainder_le") (uses := "prime_remainder") (parent := "analytic_reduction")
:::

:::proof "zero_orders_eq" (uses := "polar_function, polar_prime_remainder, landau_residue_vanishes")
Write $`U` and $`W` for the untwisted and twisted total zero orders. For $`\beta<x<1`,
the hypothesis $`W(x)\le U(x)` and the positive denominator in the
{bpref "polar_prime_remainder"}[residue formula] give Landau's real sign condition.
For real $`x\ge1` both totals vanish by nonvanishing of the entire factors.
The one-sided bound on $`R_q` becomes an exponential upper bound after $`x=e^v`.
{bpref "landau_residue_vanishes"}[Landau's lemma] gives zero residue at the chosen complex
point. Away from $`1` the residue
formula then gives equality of the orders. At $`1` both are already zero.
:::

:::lemma_ "quadratic_twist_choice" (lean := "New.exists_entireL_legendreTwist_ne_zero") (leanDocstring := "New.exists_entireL_legendreTwist_ne_zero") (parent := "analytic_reduction")
:::

:::proof "quadratic_twist_choice"
Fix the height of the box and write $`\beta=1/2+9\delta` with $`\delta>0`.
Call a prime in the class bad if at least one of its twists has a zero in the
box. The quadratic-twist zero-density estimate bounds the number of bad primes
up to $`X` by $`O(X^{1-\delta})`. In its proof, a zero forces a large truncated
theta integral by the three-lines theorem. A smoothed mean-square estimate for
the theta series, using the Pólya–Vinogradov inequality, bounds how often this happens.

The counting bound makes $`\sum_p(\log p)/p` converge over the bad primes
by partial summation, while the sum over all primes in the reduced class
diverges by Dirichlet's theorem in its logarithmically weighted form.
A prime in the class outside the bad set therefore works for every twist in the box. For related
quadratic-twist estimates, see Jutila, *On mean values of Dirichlet polynomials
with real characters*, Theorem 2.
:::

The {bpref "quadratic_twist_choice"}[prime selection] makes the twisted orders vanish
throughout the box containing the point in question. The
{bpref "zero_orders_eq"}[comparison of zero orders] then supplies the
{bpref "one_sided_criterion"}[one-sided criterion] for nonvanishing.

# Decay and variation

For the unsmoothed count write $`\mathcal{E}_q(t)=\sum_{n\le t}\lambda(n)-t/\varphi(q)`.
The {bpref "count_error_integral"}[integral of this count error] and Chebyshev's bound
control the change in $`R_q`. In the variable $`v=\log y` the same estimate supplies
the regularity needed to prove {bpref "prime_remainder_decay"}[decay at fixed modulus].

:::lemma_ "count_error_integral" (lean := "New.primeRemainder_eq_integral_countError_sub") (leanDocstring := "New.primeRemainder_eq_integral_countError_sub") (uses := "log_deriv_mean, prime_remainder") (parent := "analytic_reduction")
:::

:::proof "count_error_integral" (uses := "lambda_k_residue_class")
Apply summation by parts to the normalized Riesz sum. Each weight at $`n` contributes
$`\lambda(n)\int_n^y t^{-2}\,dt`. Integrating the main count $`t/\varphi(q)` against $`t^{-2}`
subtracts $`\log y/\varphi(q)`, leaving the constant in the stated identity.
:::

:::lemma_ "prime_remainder_variation" (lean := "New.abs_primeRemainder_sub_le") (leanDocstring := "New.abs_primeRemainder_sub_le") (uses := "prime_remainder") (parent := "analytic_reduction")
:::

:::proof "prime_remainder_variation" (uses := "count_error_integral")
Since $`0\le \lambda(n)\le 2\Lambda(n)`, Chebyshev's bound gives
$`|\mathcal{E}_q(t)|\le 13t`. Apply the {bpref "count_error_integral"}[integral identity]
over $`[y,z]` to get the bound
$`13\log(z/y)`, which is at most $`13(z-y)/y`. The logarithmic bound also states that
$`v\mapsto R_q(e^v)` is $`13`-Lipschitz on $`v\ge 0`.
:::

:::lemma_ "prime_remainder_log_variation" (lean := "New.abs_primeRemainder_exp_sub_le") (leanDocstring := "New.abs_primeRemainder_exp_sub_le") (uses := "prime_remainder") (parent := "analytic_reduction")
:::

:::proof "prime_remainder_log_variation" (uses := "count_error_integral")
Apply the logarithmic variation estimate with $`y=e^u` and $`z=e^v`. The logarithm of their
ratio is $`v-u`.
:::

:::lemma_ "log_deriv_mean_growth" (lean := "New.eventually_norm_logDerivMean_div_le") (leanDocstring := "New.eventually_norm_logDerivMean_div_le") (uses := "log_deriv_mean") (parent := "analytic_reduction")
:::

:::proof "log_deriv_mean_growth"
Use the zero-free region and logarithmic derivative bounds for the finitely many
untwisted and twisted entire factors. On the smaller region of width $`\ell^{-26}`,
all terms are holomorphic and each logarithmic derivative has norm at most
$`2\ell^{25}`. Averaging bounds the norm of $`G_q`. Since $`|s|\ge 1/2` on the region for
large $`\ell`, division by $`s` costs at most a factor of two, absorbed by the extra power
of $`\ell`.
:::

:::theorem "tauberian_decay" (lean := "New.eventually_abs_le_inv_pow_of_transform") (leanDocstring := "New.eventually_abs_le_inv_pow_of_transform") (parent := "analytic_reduction")
:::

:::proof "tauberian_decay"
For large $`u`, a normalized Taylor coefficient of the transform at $`1+H` is an average of
$`R` against a Gamma density with mean $`u` and standard deviation at most $`u^{-B-1}`.
Lipschitz continuity controls the difference of this average from $`R(u)`. Cauchy's estimate,
using a disc extending slightly to the left of $`1` inside the given region, bounds the
coefficient by $`u^{-B-1}`. The two errors sum to at most $`u^{-B}` for large $`u`.
:::

:::theorem "prime_remainder_decay" (lean := "New.eventually_abs_primeRemainder_exp_le_inv_pow") (leanDocstring := "New.eventually_abs_primeRemainder_exp_le_inv_pow") (uses := "prime_remainder") (parent := "analytic_reduction")
:::

:::proof "prime_remainder_decay" (uses := "lambda_k_residue_class, log_deriv_mean, integral_prime_remainder, prime_remainder_log_variation, log_deriv_mean_growth, tauberian_decay")
The zero-free region near $`\operatorname{Re}s=1` gives the transform enough
holomorphy to force rapid decay on the logarithmic scale. Take
$`F(s)=G_q(s)/s` and $`R(v)=R_q(e^v)` in the
{bpref "tauberian_decay"}[Tauberian theorem]. The transform is
$`(F(s)-F(1))/(s-1)` since $`G_q(1)` is real. The
{bpref "prime_remainder_log_variation"}[logarithmic variation bound] supplies
Lipschitz continuity of $`R`.

For fixed $`q,d` and large real $`T`, the
{bpref "log_deriv_mean_growth"}[growth estimate] gives
$`|F(s)|\le T^{26}` and holomorphy on
$`\operatorname{Re}s\ge 1-T^{-26}` with $`|s|\le e^T`.
Here $`T` controls the size of the region in the $`s`-plane. At a large
logarithmic argument $`v`, the Tauberian proof takes
$`T=(2B+5)\log v`. The region contains a disc extending slightly to the left
of $`1`, so Cauchy's estimate makes the normalized Taylor coefficient small.
The coefficient approximates $`R_q(e^v)` by Lipschitz continuity, giving
$`|R_q(e^v)|\le v^{-B}` for each natural $`B` and all sufficiently large $`v`.
:::

At the two moduli $`q_0` and $`1`, this decay makes the errors
{bpref "prime_remainder_cutoff"}[small at the larger cut-off]. The
{bpref "prime_remainder_variation"}[variation estimate on the original scale] is used
when passing {bpref "one_sided_bound"}[from integer to real cut-offs].
