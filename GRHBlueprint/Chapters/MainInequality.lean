import Verso
import VersoManual
import VersoBlueprint
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The main inequality" =>

Theorems A and B give a family of $`n\le d_T` independent target forms, a bound $`V` for
the logarithm of the squared covolume of its untwisted lifts, and a bound $`\delta` for its
index. Here $`d_T` is the target dimension. Theorem C supplies the lower bound for
$`V+2\delta`. Up to the errors below, the comparison is
$$`\mathrm{mainAmount}\le \frac{V+2\delta}{d_T}\le \mathrm{mainAmount}-\frac{n}{d_T}\,m\,\mathrm{totalRemainder},`
where the total remainder sums the excess of the prime sum at each $`a`-place over its
main term.

The errors per dimension are

* $`f a (\log b)^4` for the size bound in Theorem A(a)
* $`20\log(1+2b^2)\cdot f a (\log b)^3` for twice the index bound from Theorems A(b) and B
* $`3f a (\log b)^4` for the lower bound in Theorem C

The family has $`n\ge d_T/2>0`. Hence $`m\,\mathrm{totalRemainder}` is at most twice the sum of
these errors, which fits within $`f a (\log b)^5`.

:::theorem "main_inequality" (lean := "New.star_inequality") (leanDocstring := "New.star_inequality") (uses := "admissible_data, total_remainder")
:::

:::proof "main_inequality" (uses := "index_le, norm_sq_at, covolume_le, covolume_le_of_norm_sq_at_le, target_lattice, main_amount, main_amount_nonneg, ramified_source_forms, short_span, short_index, enough_forms, long_forms")
Choose the translates given by Theorem B. For each of them, the images of the short integral
source forms span the full translated image by Theorem A(a). Take a basis from the union of
these images, so $`n\ge (1-4/b^2)d_T`. Each basis vector's untwisted lift has all its conjugate
squared norms bounded by Theorem A(a). Hadamard's inequality gives $`V` by multiplying the
logarithmic squared-norm bound by $`n`. Theorem A(b) bounds the index by $`2 f a (\log b)^3` times
the complex dimension of the ramified source forms times the number of chosen translates.
Apply the translate budget from Theorem B to obtain $`\delta`.

Apply Theorem C to this same family. Since the main amount is nonnegative, the main amount
plus the size error is also nonnegative. Replace its coefficient $`n` on the upper side by
$`d_T` and cancel the main amount against the lower side. The remaining term
$`n m\,\mathrm{totalRemainder}` is at most $`d_T` times the combined errors. Dividing by $`n`
and using $`d_T\le 2n` gives the bound.
:::
