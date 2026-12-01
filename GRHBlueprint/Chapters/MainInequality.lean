import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The main inequality" =>

The three theorems assemble and bound one independent family of $`n\le d_T` target forms
in the space carrying the {bpref "target_lattice"}[target lattice].
{bpref "short_span"}[Theorem A(a)] supplies short lifted images, and
{bpref "short_index"}[Theorem A(b)] controls their index.
{bpref "enough_forms"}[Theorem B] ensures that the family spans nearly all $`d_T` dimensions.
Let $`V` be a {bpref "covolume_le"}[bound on the logarithm of the squared covolume] of its
untwisted lifts, and let $`\delta` bound its {bpref "index_le"}[logarithmic index].
{bpref "long_forms"}[Theorem C] bounds $`V+2\delta` from below. With the error allowances
listed below suppressed, the schematic comparison is
$$`\mathrm{mainAmount}\le \frac{V+2\delta}{d_T}\le \mathrm{mainAmount}-\frac{n}{d_T}\,m\,\mathrm{totalRemainder},`
where the {bpref "main_amount"}[main amount] is common to both bounds and the
{bpref "total_remainder"}[total remainder] sums the excess of the prime sum at each $`a`-place
over its main term.

The errors per dimension are

* $`f a (\log b)^4` for the size bound in Theorem A(a)
* $`20\log(1+2b^2)\cdot f a (\log b)^3` for twice the index bound from Theorems A(b) and B
* $`3f a (\log b)^4` for the lower bound in Theorem C

In the figure, $`\dim T=d_T` is the target dimension. The two allowances in the overview are
$`E_C=3S` and $`E_{AB}=S+2I`.

{grh_figure "cancellation"}

The family has $`n\ge d_T/2>0`. Hence $`m\,\mathrm{totalRemainder}` is at most twice the sum of
these errors, which fits within $`f a (\log b)^5`.

:::theorem "main_inequality" (lean := "New.star_inequality") (leanDocstring := "New.star_inequality") (uses := "admissible_data, total_remainder") (parent := "central_inequality")
:::

:::proof "main_inequality" (uses := "index_le, norm_sq_at, covolume_le, covolume_le_of_norm_sq_at_le, target_lattice, main_amount, main_amount_nonneg, ramified_source_forms, short_span, short_index, enough_forms, long_forms")
Choose the translates given by {bpref "enough_forms"}[Theorem B]. For each of them, the
images of the short integral source forms span the full translated image by
{bpref "short_span"}[Theorem A(a)]. Select a basis of their combined span from the union of
these images, so $`n\ge (1-4/b^2)d_T`. The shortness condition bounds the
{bpref "norm_sq_at"}[squared norm] of each untwisted lift after every field automorphism of
$`\mathbb{C}`. The {bpref "covolume_le_of_norm_sq_at_le"}[covolume bound from Hadamard’s inequality]
multiplies the logarithmic squared-norm bound by $`n` to give $`V`.
{bpref "short_index"}[Theorem A(b)] bounds the index by $`2 f a (\log b)^3` times the complex
dimension of the {bpref "ramified_source_forms"}[ramified source forms] times the number of
chosen translates. Apply the translate budget from Theorem B to obtain $`\delta`.

Apply {bpref "long_forms"}[Theorem C] to this same family. Because the
{bpref "main_amount_nonneg"}[main amount is nonnegative], the main amount plus the size error
is also nonnegative. Replace its coefficient $`n` on the upper side by $`d_T` and cancel the
main amount against the lower side. The remaining term $`n m\,\mathrm{totalRemainder}` is at
most $`d_T` times the combined errors. Dividing by $`n` and using $`d_T\le 2n` gives the bound.
:::

The {bpref "remainder_at_data"}[prime-remainder estimate at admissible data] puts this bound
into the form used by the one-sided nonvanishing criterion.
