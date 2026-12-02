import Verso
import VersoManual
import VersoBlueprint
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
When $`-n\tau` is a $`b`-place, its class is $`-1` modulo $`q_0`. The class of $`\tau` is $`1` exactly
when $`n \equiv 1 \pmod{q_0}`. In that case multiplication by the place of $`-n` gives a bijection
from the qualifying $`a`-places to the $`b`-places.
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
:::

:::proof "total_remainder_eq" (uses := "log_deriv_mean, prime_sum, main_prime_sum, sum_a_places_prime_sum")
For the {bpref "main_prime_sum"}[expected value], sum the logarithms of the weights by
starting with $`a/x_1` everywhere and replacing it by $`a/x` on $`\Phi_b`. Since
$`f=\#\Phi_a\varphi(q_0)`, $`\#\Phi_a` times the expected value is exactly the logarithmic
and constant contribution in the {bpref "sum_a_places_prime_sum"}[sum over the a-places].
Subtract it to obtain the remainder.
:::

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
Compare the logarithmic bounds for the parameters to obtain $`x^4 f a \le mkb\,\#\Phi_a`.
The {bpref "direction_amount_bounds"}[lower bound for the direction amount] then gives $`mkb\,\#\Phi_a \le \mathrm{main}`.
:::

:::lemma_ "main_amount_nonneg" (lean := "New.Data.mainAmount_nonneg") (leanDocstring := "New.Data.mainAmount_nonneg") (uses := "admissible_data, main_amount") (parent := "data_and_prime_sums")
:::

:::proof "main_amount_nonneg" (uses := "main_amount_lower")
The {bpref "main_amount_lower"}[lower bound] $`x^4 f a` is nonnegative.
:::
