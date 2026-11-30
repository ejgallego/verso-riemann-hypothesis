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

Each derivative contributes an archimedean size and a guaranteed prime divisibility. Their
difference, summed over places, is the cost of one direction. For the derivatives of order $`a` at
the $`a`-places, summing the divisibilities over places gives a second quantity, the total
remainder. It retains the contribution of the weighted prime-counting error at the two cut-offs.

:::definition "prime_sum" (lean := "New.Data.primeSum") (leanDocstring := "New.Data.primeSum") (uses := "admissible_data, lambda_k_residue_class")
:::

:::definition "jet_size" (lean := "New.Data.jetSize") (leanDocstring := "New.Data.jetSize") (uses := "admissible_data")
:::

:::definition "direction_amount" (lean := "New.Data.directionAmount") (leanDocstring := "New.Data.directionAmount") (uses := "admissible_data, prime_sum, jet_size")
:::

:::definition "main_amount" (lean := "New.Data.mainAmount") (leanDocstring := "New.Data.mainAmount") (uses := "admissible_data, direction_amount")
:::

:::definition "main_prime_sum" (lean := "New.Data.mainPrimeSum") (leanDocstring := "New.Data.mainPrimeSum") (uses := "admissible_data, log_deriv_mean")
:::

:::definition "total_remainder" (lean := "New.Data.totalRemainder") (leanDocstring := "New.Data.totalRemainder") (uses := "admissible_data, prime_sum, main_prime_sum")
:::

# Summing over the places

:::lemma_ "b_place_count" (lean := "New.Data.card_filter_mem_bPlaces") (leanDocstring := "New.Data.card_filter_mem_bPlaces") (uses := "admissible_data")
:::

:::proof "b_place_count"
When $`-n\tau` is a $`b`-place, its class is $`-1` modulo $`q_0`. The class of $`\tau` is $`1` exactly
when $`n \equiv 1 \pmod{q_0}`. In that case multiplication by the place of $`-n` gives a bijection
from the qualifying $`a`-places to the $`b`-places.
:::

:::lemma_ "sum_a_places_prime_sum" (lean := "New.Data.sum_aPlaces_primeSum") (leanDocstring := "New.Data.sum_aPlaces_primeSum") (uses := "admissible_data, log_deriv_mean, prime_remainder, prime_sum")
:::

:::proof "sum_a_places_prime_sum" (uses := "lambda_k_residue_class, b_place_count, prime_remainder_window")
Exchange the sums over integers and places. At every place start with the weight $`a/x_1`. For the
integers in the class $`1` modulo $`q_0`, the place count gives exactly $`\#\Phi_b` corrections
from weight $`a/x_1` to weight $`a/x`. Use the positive-part formula for the remainder on the
unrestricted sum at $`x_1` and on the two sums in the class $`1` at $`x` and $`x_1`.
Subtracting the latter removes the constant $`c_{q_0}`.
:::

:::lemma_ "total_remainder_eq" (lean := "New.Data.totalRemainder_eq") (leanDocstring := "New.Data.totalRemainder_eq") (uses := "admissible_data, prime_remainder, total_remainder")
:::

:::proof "total_remainder_eq" (uses := "log_deriv_mean, prime_sum, main_prime_sum, sum_a_places_prime_sum")
In the expected value, sum the logarithms of the weights by using $`a/x_1` everywhere and
then replacing it by $`a/x` on $`\Phi_b`. Since $`f=\#\Phi_a\varphi(q_0)`,
$`\#\Phi_a` times the expected value is exactly the logarithmic and constant contribution
in the sum of the prime sums. Subtract it to obtain the remainder.
:::

# The size of one direction

:::lemma_ "direction_amount_bounds" (lean := "New.Data.directionAmount_mem_Icc") (leanDocstring := "New.Data.directionAmount_mem_Icc") (uses := "admissible_data, direction_amount")
:::

:::proof "direction_amount_bounds" (uses := "prime_sum, jet_size")
At weight $`y=\kappa(\tau)` the prime sum lies in $`[0,y\log b]` and the jet size lies in
$`[20y\log b,25y\log b]`. Thus each difference is between $`y\log b` and $`25y\log b`.
For the lower bound keep only the $`b`-places, each of weight $`b`, and use
$`\#\Phi_b\log b \ge \#\Phi_a`. For the upper bound use $`y\le b` at every place.
:::

:::lemma_ "main_amount_lower" (lean := "New.Data.le_mainAmount") (leanDocstring := "New.Data.le_mainAmount") (uses := "admissible_data, main_amount")
:::

:::proof "main_amount_lower" (uses := "direction_amount, direction_amount_bounds")
Compare the logarithmic bounds for the parameters to obtain $`x^4 f a \le mkb\,\#\Phi_a`.
The lower bound for the direction amount then gives $`mkb\,\#\Phi_a \le \mathrm{main}`.
:::

:::lemma_ "main_amount_nonneg" (lean := "New.Data.mainAmount_nonneg") (leanDocstring := "New.Data.mainAmount_nonneg") (uses := "admissible_data, main_amount")
:::

:::proof "main_amount_nonneg" (uses := "main_amount_lower")
The lower bound $`x^4 f a` is nonnegative.
:::
