import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main
import New.Reduction.PrimeSums

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Prime sums and the main amount" =>
%%%
htmlSplit := .never
%%%

In the {bpref "admissible_data"}[admissible data], each derivative has an archimedean size cost
and a prime sum that measures its guaranteed divisibility. Subtract the prime sum from the size
cost at each infinite place and add the differences to get the
{bpref "direction_amount"}[cost of one direction]. The {bpref "main_amount"}[main amount]
is $`mk` times this cost. It is the term that cancels in
{bpref "main_inequality"}[the main inequality].

For derivatives of order $`a` at the $`a`-places, subtract the expected value from each prime
sum and add the differences. The resulting {bpref "total_remainder"}[total remainder] retains
the {bpref "prime_remainder"}[weighted prime-counting errors] at $`x` and $`x_1`.

:::definition "prime_sum" (lean := "New.Data.primeSum") (leanDocstring := "New.Data.primeSum") (uses := "admissible_data, lambda_k_residue_class") (parent := "data_and_prime_sums")
:::

:::definition "jet_size" (lean := "New.Data.jetSize") (leanDocstring := "New.Data.jetSize") (uses := "admissible_data") (parent := "data_and_prime_sums")
:::

:::definition "direction_amount" (lean := "New.Data.directionAmount") (leanDocstring := "New.Data.directionAmount") (uses := "admissible_data, prime_sum, jet_size") (parent := "data_and_prime_sums")
:::

:::definition "main_amount" (lean := "New.Data.mainAmount") (leanDocstring := "New.Data.mainAmount") (uses := "admissible_data, direction_amount") (parent := "data_and_prime_sums")
:::

:::definition "main_prime_sum" (lean := "New.Data.mainPrimeSum") (leanDocstring := "New.Data.mainPrimeSum") (uses := "admissible_data, log_deriv_mean") (parent := "data_and_prime_sums")
:::

:::definition "total_remainder" (lean := "New.Data.totalRemainder") (leanDocstring := "New.Data.totalRemainder") (uses := "admissible_data, prime_sum, main_prime_sum") (parent := "data_and_prime_sums")
:::

# Summing over the places

The class of each integer modulo $`q_0` determines which weights occur when the order-$`a`
prime sums are added. This class count explains how the modulus $`q_0` enters the
{bpref "remainder_at_data"}[remainder estimate at the admissible data].

:::lemma_ "b_place_count" (lean := "New.Data.card_filter_mem_bPlaces") (leanDocstring := "New.Data.card_filter_mem_bPlaces") (uses := "admissible_data") (parent := "data_and_prime_sums")
:::

:::proof "b_place_count"
An $`a`-place has class $`1` modulo $`q_0` and a $`b`-place has class $`-1`.
Thus $`-n\tau` can be a $`b`-place for an $`a`-place $`\tau` only if
$`n\equiv1\pmod{q_0}`. In that class, multiplication by the place of $`-n`
maps the qualifying $`a`-places bijectively onto $`\Phi_b`. Each $`b`-place
therefore contributes exactly one change of weight in the prime sum.
:::

:::lemma_ "sum_a_places_prime_sum" (lean := "New.Data.sum_aPlaces_primeSum") (leanDocstring := "New.Data.sum_aPlaces_primeSum") (uses := "admissible_data, log_deriv_mean, prime_remainder, prime_sum") (parent := "data_and_prime_sums")
:::

:::proof "sum_a_places_prime_sum" (uses := "lambda_k_residue_class, b_place_count, prime_remainder_window")
Exchange the sums over integers and places. At every place start with the weight $`a/x_1`. For the
integers in the class $`1` modulo $`q_0`, the {bpref "b_place_count"}[place count] gives
exactly $`\#\Phi_b` corrections from weight $`a/x_1` to weight $`a/x`. Use the
{bpref "prime_remainder_window"}[positive-part formula for the remainder] on the unrestricted
sum at $`x_1` and on the two sums in the class $`1` at $`x` and $`x_1`.
Subtracting the latter removes the constant $`c_{q_0}`.
:::

:::lemma_ "total_remainder_eq" (lean := "New.Data.totalRemainder_eq") (leanDocstring := "New.Data.totalRemainder_eq") (uses := "admissible_data, prime_remainder, total_remainder") (parent := "data_and_prime_sums")
Fix admissible data with quadratic prime $`d`, base modulus $`q_0`, cut-offs
$`x,x_1` and $`a=xb`. Let $`\Phi_a` be the infinite places in class $`1`
modulo $`q_0` and $`\Phi_b` the chosen sparse subset of those in class
$`-1` modulo $`q_0`. The weight $`\kappa(\tau)` at an infinite place $`\tau`
is $`b` on $`\Phi_b` and $`a/x_1` elsewhere.

For a positive modulus $`q` coprime to $`d` let
$`\lambda_q(n)=\Lambda(n)(1-(n/d))` when $`n\equiv1\pmod q` and zero
otherwise. Here $`\Lambda` is the von Mangoldt function and $`(n/d)` is the
Legendre symbol. For real $`y>0` write
$$`\begin{aligned}
R_q(y)&=\sum_{1\le n\le y}\lambda_q(n)\left(\frac1n-\frac1y\right)\\
&\quad-\frac{\log y}{\varphi(q)}-c_q(d).
\end{aligned}`
Here $`\varphi` is Euler’s totient and $`c_q(d)` is the constant for which
$`R_q(y)\to0` as $`y\to\infty`. Both $`\lambda_q` and $`R_q` use the same
prime $`d`, including at $`q=q_0` and $`q=1`.

For each $`\tau\in\Phi_a` subtract $`a(\log(a/\bar\kappa)+c_1(d))`
from its order-$`a` prime sum
$$`\sum_{1\le n\le a}\lambda_1(n)\left(\frac an-\kappa(-n\cdot\tau)\right)^+.`
Here $`t^+=\max(t,0)` and $`\bar\kappa` is the geometric mean of the weights
at all infinite places. Translate $`\tau` by the class of $`-n` modulo
$`q_1`, the order of the chosen root of unity, to obtain $`-n\cdot\tau`.
For a nonunit class use the identity, leaving $`\tau` unchanged.

The sum $`R` of these signed differences over $`\Phi_a` is given by
$$`\begin{aligned}
R&=a|\Phi_b|\bigl(R_{q_0}(x)-R_{q_0}(x_1)\bigr)\\
 &\quad+a|\Phi_a|R_1(x_1).
\end{aligned}`
:::

:::proof "total_remainder_eq" (uses := "log_deriv_mean, prime_sum, main_prime_sum, sum_a_places_prime_sum")
Every $`a`-place contributes the window with weight $`a/x_1`, which gives
the unrestricted remainder $`R_1(x_1)`. For $`n\equiv1\pmod{q_0}`, the
{bpref "b_place_count"}[place count] replaces that window by the one with
weight $`a/x` exactly $`\#\Phi_b` times. These corrections contribute the
difference $`R_{q_0}(x)-R_{q_0}(x_1)`.

For the {bpref "main_prime_sum"}[expected value], sum the logarithms of the
same weights. Since $`f=\#\Phi_a\varphi(q_0)`, multiplying the expected value
by $`\#\Phi_a` gives exactly the logarithmic and constant terms in the
{bpref "sum_a_places_prime_sum"}[sum over the a-places]. Subtracting leaves
$`a\bigl(\#\Phi_a R_1(x_1)+\#\Phi_b(R_{q_0}(x)-R_{q_0}(x_1))\bigr)`.
:::

{grh_figure "remainder-terms"}

# The size of one direction

The first row contributes the long order $`a` at the $`a`-places. In the size estimate,
the next $`k-1` rows have main order $`\kappa(\tau)` at place $`\tau`, before row slack is
added. The upper bound counts $`k` copies of this nonnegative jet term per lift. Using
the same factor in the finite-place contribution gives the main amount, the net size
minus divisibility across the $`m` lifts.

:::lemma_ "direction_amount_bounds" (lean := "New.Data.directionAmount_mem_Icc") (leanDocstring := "New.Data.directionAmount_mem_Icc") (uses := "admissible_data, direction_amount") (parent := "data_and_prime_sums")
:::

:::proof "direction_amount_bounds" (uses := "prime_sum, jet_size")
At weight $`y=\kappa(\tau)` the {bpref "prime_sum"}[prime sum] lies in $`[0,y\log b]`
and the {bpref "jet_size"}[jet size] lies in $`[20y\log b,25y\log b]`. Thus each difference is between $`y\log b` and $`25y\log b`.
For the lower bound keep only the $`b`-places, each of weight $`b`, and use
$`\#\Phi_b\log b \ge \#\Phi_a`. For the upper bound use $`y\le b` at every place.
:::

:::lemma_ "main_amount_lower" (lean := "New.Data.le_mainAmount") (leanDocstring := "New.Data.le_mainAmount") (uses := "admissible_data, main_amount") (parent := "data_and_prime_sums")
:::

:::proof "main_amount_lower" (uses := "direction_amount, direction_amount_bounds")
The logarithmic parameter bounds give $`x^4 f a\le mkb\,\#\Phi_a`.
By the {bpref "direction_amount_bounds"}[lower bound for one direction],
multiplying its cost by $`mk` gives a main amount $`M\ge mkb\,\#\Phi_a`.
In particular $`M\ge x^4fa\ge0`. In {bpref "main_inequality"}[the main inequality],
the error allowance $`S=fa(\log b)^4` is also nonnegative. Thus the rank bound
$`n\le d_T` gives $`n(M+S)\le d_T(M+S)`, and the term $`d_T M` cancels exactly.
:::

:::lemma_ "main_amount_nonneg" (lean := "New.Data.mainAmount_nonneg") (leanDocstring := "New.Data.mainAmount_nonneg") (uses := "admissible_data, main_amount") (parent := "data_and_prime_sums")
:::

:::proof "main_amount_nonneg" (uses := "main_amount_lower")
The {bpref "main_amount_lower"}[lower bound] $`x^4 f a` is nonnegative.
:::
