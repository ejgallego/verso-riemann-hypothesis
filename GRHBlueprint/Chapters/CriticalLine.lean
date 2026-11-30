import Verso
import VersoManual
import VersoBlueprint
import Statements
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). The docstrings of `public_primitive_zeros` and
`public_rh` are brief, so the paragraph before each states the full
quantifiers. Proof prose paraphrases the `--` comments inside each Lean
proof.
Chapter intro: leading module docstring of `New/Main.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Zeros on the critical line" =>

Assume half-plane nonvanishing for every Dirichlet character, with the principal pole at $`s = 1`
excepted. In the open strip $`0 < \operatorname{Re} s < 1` the functional equation pairs a zero
$`s` of $`L(\cdot, \chi)` with the reflected zero $`1 - s` of $`L(\cdot, \chi^{-1})`. Neither lies
to the right of $`1/2`, so both have real part $`1/2`. For $`\zeta`, a nontrivial zero is reflected
in the same way through the completed zeta function. This passage from the half-plane to the
critical line is a known result; the nonvanishing itself is the main theorem in half-plane form.

The two reflection lemmas take the half-plane statement as a hypothesis $`h`. The unconditional
proof enters only when the public theorems at the end of this chapter apply them.

:::lemma_ "dirichlet_reflection" (lean := "New.zeros_on_line") (leanDocstring := "New.zeros_on_line") (uses := "half_plane_statement")
:::

:::proof "dirichlet_reflection"
For $`0 < \operatorname{Re} s < 1` the gamma factor is regular, so a zero $`s` of
$`L(\cdot, \chi)` gives the zero $`1 - s` of $`L(\cdot, \chi^{-1})`. The hypothesis bounds the
real parts of both zeros by $`1/2`.
:::

:::lemma_ "zeta_reflection" (lean := "New.zeta_zeros_on_line") (leanDocstring := "New.zeta_zeros_on_line") (uses := "half_plane_statement")
:::

:::proof "zeta_reflection"
The poles of the gamma factor $`\Gamma_\mathbb{R}` are $`0, -2, -4, \ldots`, all excluded: the
point $`0` because $`\zeta(0) = -1/2`, the negative even integers by hypothesis. So
$`s` is a zero of the completed zeta function, which is symmetric under $`s \mapsto 1 - s`. Since
$`\zeta` is the $`L`-function of the character modulo $`1`, neither zero lies to the right of
$`1/2`.
:::

The public statements follow.

:::theorem "public_half_plane" (lean := "LFunction_ne_zero_of_half_lt_re") (leanDocstring := "LFunction_ne_zero_of_half_lt_re") (uses := "half_plane_statement")
:::

:::proof "public_half_plane" (uses := "grh_half_plane")
This is the main theorem in half-plane form.
:::

:::theorem "public_dirichlet_zeros" (lean := "LFunction_eq_zero_re") (leanDocstring := "LFunction_eq_zero_re")
:::

:::proof "public_dirichlet_zeros" (uses := "grh_half_plane, dirichlet_reflection")
Apply the Dirichlet reflection lemma to the main theorem in half-plane form.
:::

For a primitive character the statement is a special case: for every $`N \ge 1` and every
*primitive* Dirichlet character $`\chi` modulo $`N`, every zero $`s` of $`L(s, \chi)` with
$`0 < \operatorname{Re} s < 1` has $`\operatorname{Re} s = 1/2`.

:::theorem "public_primitive_zeros" (lean := "LFunction_eq_zero_re_of_isPrimitive") (leanDocstring := "LFunction_eq_zero_re_of_isPrimitive")
:::

:::proof "public_primitive_zeros" (uses := "public_dirichlet_zeros")
Forget the primitivity hypothesis.
:::

Mathlib's statement of the Riemann Hypothesis says: every zero $`s \ne 1` of $`\zeta` that is not
of the form $`s = -2(n+1)` for a natural number $`n` has $`\operatorname{Re} s = 1/2`.

:::theorem "public_rh" (lean := "riemannHypothesis") (leanDocstring := "riemannHypothesis")
:::

:::proof "public_rh" (uses := "grh_half_plane, zeta_reflection")
Apply the zeta reflection lemma to the main theorem in half-plane form.
:::

:::theorem "public_zeta_zeros" (lean := "riemannZeta_eq_zero_re") (leanDocstring := "riemannZeta_eq_zero_re")
:::

:::proof "public_zeta_zeros" (uses := "public_rh")
This is the Riemann Hypothesis as stated in Mathlib.
:::
