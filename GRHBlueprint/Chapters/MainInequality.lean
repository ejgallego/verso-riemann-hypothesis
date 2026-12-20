import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The main inequality" =>

The three theorems assemble and bound one independent family of $`n` forms in the complex
target space of dimension $`d_T>0` carrying the {bpref "target_lattice"}[target lattice].
{bpref "short_span"}[Theorem A(a)] supplies short lifted images, and
{bpref "short_index"}[Theorem A(b)] controls their index.
{bpref "enough_forms"}[Theorem B] lets us choose $`n\ge(1-4/b^2)d_T`, and independence gives
$`n\le d_T`. Let $`V` be a {bpref "covolume_le"}[bound on the logarithm of the squared covolume] of its
untwisted lifts, and let $`\delta` bound its {bpref "index_le"}[logarithmic index].
{bpref "long_forms"}[Theorem C] bounds the sum $`V+2\delta` from below.

Write $`M` for the {bpref "main_amount"}[main amount] and $`R` for the
{bpref "total_remainder"}[signed total remainder], the sum over $`a`-places of the order-$`a`
prime sum minus its expected value. Let $`m` be the number of lifts in a chain.

The three terms in the error budget are

* $`S=f a(\log b)^4` for the size bound in Theorem A(a)
* $`2I` for twice the logarithmic index bound per dimension from Theorems A(b) and B,
  where $`I=10\log(1+2b^2)\,f a(\log b)^3`
* $`3S` for the lower bound in Theorem C

In the size estimate, rational normalization cancels the finite-place gains up to the size
allowance. Those gains include the $`a`-place excess
$`R` once for each lift in the chain. For each chosen image of a short generator, the
squared norm of the untwisted lift is at most $`e^{M-mR+S}` after applying any field
automorphism to its coordinates. The $`n` bounds give $`V=n(M-mR+S)`, which contributes
$`-(n/d_T)mR` to the normalized upper bound.

The comparison uses $`E_C=3S` and $`E_{AB}=S+2I`.
$$`M-E_C\ \le\ \frac{V+2\delta}{d_T}\ \le\ M-\frac{n}{d_T}\,mR+E_{AB}.`

{grh_figure "cancellation"}

At the chosen scale, $`n\ge 7d_T/8>0`. After canceling $`M` and dividing by $`n/d_T`,
the nonnegative error sum gives $`mR\le \tfrac87(E_C+E_{AB})\le 56S\le f a(\log b)^5`.

:::theorem "main_inequality" (lean := "New.star_inequality") (leanDocstring := "New.star_inequality") (uses := "admissible_data, total_remainder") (parent := "central_inequality")
For any admissible data, let $`R` be the sum over the $`a`-places of the order-$`a`
prime sum minus its main term. Let $`m` count the lifts and $`f` the infinite places.
Write $`a=xb` for the long order and $`b` for the weight at the $`b`-places. Then
$$`mR\le f a(\log b)^5.`

The parameters are a positive multiple $`q_0` of $`18480` and a prime
$`d\equiv q_0/2-1\pmod{q_0}`. They enter the bound through the admissible data.
The scales satisfy $`(\log b)^{100}\le x`, $`x^{1000}\le x_1`,
$`x_1^{100}\le b` and $`\log\log b\ge 100\,C_P`, where $`C_P`
depends only on these parameters.
:::

:::proof "main_inequality" (uses := "index_le, norm_sq_at, covolume_le, covolume_le_of_norm_sq_at_le, target_lattice, main_amount, main_amount_nonneg, ramified_source_forms, short_span, short_index, enough_forms, long_forms")
Choose the translates given by {bpref "enough_forms"}[Theorem B]. For each of them, the
images of the short integral source forms span the full translated image by
{bpref "short_span"}[Theorem A(a)]. Select a basis of their combined span from the union of
these images, so $`n\ge (1-4/b^2)d_T`. The shortness condition bounds the
{bpref "norm_sq_at"}[squared norm] of each untwisted lift by $`e^{M-mR+S}` after applying any
field automorphism of $`\mathbb{C}` to its coordinates. The
{bpref "covolume_le_of_norm_sq_at_le"}[covolume bound from Hadamard’s inequality]
multiplies the exponent by $`n` to give $`V`.
{bpref "short_index"}[Theorem A(b)] bounds the logarithmic index by $`2 f a(\log b)^3` times
the complex dimension of the {bpref "ramified_source_forms"}[ramified source forms] times the
number of chosen translates. Apply the translate budget from Theorem B to take $`\delta=d_T I`.

Apply {bpref "long_forms"}[Theorem C] to this same family. Because the
{bpref "main_amount_nonneg"}[main amount is nonnegative] and $`S\ge0`, the upper bound may
replace $`n(M+S)` by $`d_T(M+S)`. Cancel $`d_T M` against the lower side to obtain
$`nmR\le d_T(E_C+E_{AB})`. The scale bounds give $`\log(1+2b^2)\le(9/4)\log b` and hence $`I\le(45/2)S`.
Thus $`E_C+E_{AB}\le49S`. Since $`n\ge7d_T/8`, division gives $`mR\le56S`,
and $`56\le\log b` supplies the final factor.
:::

The {bpref "remainder_at_data"}[prime-remainder estimate at admissible data] puts this bound
into the form used by the one-sided nonvanishing criterion.
