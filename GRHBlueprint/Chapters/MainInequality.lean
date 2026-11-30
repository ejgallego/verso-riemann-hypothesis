import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: two-sided comparison and error table of the leading module
docstring of `New/Reduction/MainInequality.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Informal

#doc (Manual) "The main inequality" =>

One covolume, corrected by an index, is bounded from both sides. Write $`\dim` for the dimension of
the target, $`\mathrm{main}` for the main amount and $`\mathrm{rem}` for the total remainder, a
weighted sum over primes less its expected value. Theorems A and B give a family of
$`n \le \dim` target forms, a bound $`V` for the logarithm of the squared covolume of its lifts and
a bound $`\delta` for its index. Up to errors,
$$`\mathrm{main} \le \frac{V + 2\delta}{\dim} \le \mathrm{main} - \frac{n}{\dim}\, m\,\mathrm{rem},`
where the lower bound is Theorem C. The main amount cancels.

The errors per dimension are:

* size, from Theorem A (a): $`f a \log^4 b`;
* index, from Theorems A (b) and B: $`20 \log(1 + 2b^2) \cdot f a \log^3 b`;
* covolume, from Theorem C: $`3 f a \log^4 b`.

The index enters twice, and the list shows the doubled amount. The family has $`n \ge \dim/2`
members, so $`m\,\mathrm{rem}` is at most twice the sum, and twice the sum is at most
$`f a \log^5 b`.

:::theorem "main_inequality" (lean := "New.star_inequality") (leanDocstring := "New.star_inequality") (uses := "admissible_data")
:::

:::proof "main_inequality" (uses := "target_lattice, short_span, short_index, enough_forms, long_forms, index_le, norm_sq_at, covolume_le, covolume_le_of_norm_sq_at_le")
Choose many independent images of short integral forms, bound their covolume and index from above,
and compare with the lower bound of Theorem C. The family: among the forms $`g\mathfrak{p}\varphi`
with $`g \in t` and $`\varphi` short, a basis of their span. Covolume: each form has squared length
at most the bound of Theorem A (a), so Hadamard's inequality bounds the Gram determinant. Index:
each translate in $`t` contributes at most $`2 f a (\log b)^3` per dimension of the source. Comparison: as
the main amount plus the loss is nonnegative and $`n \le \dim`, the terms $`\dim \cdot \mathrm{main}`
cancel.
:::
