import Verso
import VersoManual
import VersoBlueprint
import Main

/-
Statements are adopted from each declaration's own `/-- … -/` docstring
(`leanDocstring`). Proof prose paraphrases the `--` comments inside each
Lean proof.
Chapter intro: leading module docstrings of `New/Reduction/Data/AdmissibleData.lean`
and `New/Reduction/IntegralTargetForms.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Admissible data and the target lattice" =>

Fix parameters $`P`: a positive multiple $`q_0` of $`18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11` and a
prime $`d \equiv q_0/2 - 1 \pmod{q_0}`, which determine the field $`K = \mathbb{Q}(\sqrt{-d})`.
The data $`D` for $`P` are the objects that grow with the length $`x` of the prime sum: scales,
ranks, the field $`E = K(\zeta)` with $`\zeta` a primitive $`q_1`-th root of unity, the
$`a`-places and $`b`-places, weights, three primes, and numbers read
off from them. The scales and ranks are only asked to lie in ranges; the number $`m` of lifts is a
power of $`2` and the rank $`r` is a power of $`3`.

The target forms have no evident integral structure, so a target form is called integral if its
lifts are. The lifts $`\Theta_\vartheta`, with the inner products, conjugates and integrality of
algebraic forms, make the target a twisted lattice. Its twists are the $`m`-fold twists
$`\vartheta`, and $`\vartheta` is allowed at $`l` if the norm of its modulus is prime to $`l`.

:::definition "admissible_data" (lean := "New.Data") (leanDocstring := "New.Data")
:::

:::definition "target_lattice" (lean := "New.Data.targetLattice") (leanDocstring := "New.Data.targetLattice") (uses := "admissible_data, twisted_lattice")
:::
