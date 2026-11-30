import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). The paragraph before `long_forms` states the exact
quantifiers of its index and covolume hypotheses (Astra's fix #4 in astra-003),
which the docstring leaves implicit. Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstring of `New/Determinant/Twist/LongForms.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Integral forms are long" =>

Theorem C bounds from below the covolume plus twice the index of a family of target forms that
spans almost all of the target. The target forms are a twisted lattice, and the bound follows from
a general inequality for twisted lattices with four inputs: auxiliary forms that complete a family
to a basis, a family of twists $`\xi_\iota`, the injectivity of the lifts $`\Theta_\xi`, and
the height of $`Z(1)/Z(\xi_\iota)`, where $`Z(\xi) = \det(\Theta_\xi^* \Theta_\xi)` is the
chain determinant. Here $`d_T` is the dimension of the target, and $`t = 5r`.

In Theorem C, $`d` is the target dimension $`d_T`, the forms are complex-linearly independent,
and the two hypotheses have the following precise meaning. *Index at most* $`\delta`: there is one
loss $`\delta_\ell \ge 0` for each prime $`\ell`, with $`\sum_{\ell \in U} \delta_\ell \log \ell \le \delta`
for every finite set $`U` of primes, such that for each $`\iota \mid \ell` a single matrix over
$`\mathcal{O}_\iota`, with determinant of valuation at most $`\delta_\ell`, carries $`y` to vectors
whose lifts are integral at $`\iota` for every twist allowed at $`\ell`. *Covolume at most* $`c`:
$`c` is a logarithmic bound on the squared covolume, so the Gram determinant of every conjugate of
the untwisted lift $`\Theta_1 y` is at most $`e^c` in absolute value.

:::theorem "long_forms" (lean := "New.Data.integral_forms_long") (leanDocstring := "New.Data.integral_forms_long") (uses := "admissible_data, target_lattice, index_le, covolume_le")
:::

:::proof "long_forms" (uses := "norm_sq_at, covolume_add_index_nonneg")
Complete $`y` to a basis by auxiliary forms $`z`. For each pair
$`(\ell, \iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell)`, choose the allowed twist
$`\xi_\iota = \theta(\iota)`. The factor $`|\gamma|^{-2}` is a power of $`\mathrm{Nm}\,Q` times
$`2 m^2 t` inverse ratios of Hecke values. The two terms $`d_T b` are absorbed in the error.
:::
