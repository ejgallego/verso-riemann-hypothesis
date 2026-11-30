import Verso
import VersoManual
import VersoBlueprint
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Integral forms are long" =>

Theorem C bounds from below the sum of the logarithmic squared-covolume bound and twice the
index bound for an independent family of $`n` target forms that spans almost all of the target. Write $`d_T` for
the dimension of the target forms. The twisted lattice uses the chain of theta lifts
$`\Theta_\xi` for an $`m`-fold twist $`\xi`. At $`\iota\mid\ell`, a twist is allowed if the norm of
its modulus is prime to $`\ell`.

An index bound $`\delta` gives losses $`\delta_\ell\ge 0`, one for each prime, with
$`\sum_{\ell\in U}\delta_\ell\log\ell\le\delta` for every finite set $`U` of primes. For every
isomorphism $`\iota:\mathbb{C}\simeq\overline{\mathbb{Q}}_\ell` there is an $`n\times n`
matrix $`u` over the valuation ring $`\mathcal{O}_\iota` with
$`\ell^{-\delta_\ell}\le\|\iota(\det u)\|_\ell`. For every row of this matrix the combination
$`\sum_k u_{ik}y_k` has integral lift at $`\iota` for every twist allowed at $`\ell`.
A covolume bound $`c` means that for every field automorphism $`\sigma` of $`\mathbb{C}`, one
applies $`\sigma` to the coordinates of the untwisted lifts $`\Theta_1 y_i` and forms their
Gram determinant using the rational Gram matrix of the target of the lift. The absolute
value of every such determinant is at most $`e^c`.

The lower bound with an explicit completion cost uses auxiliary forms to complete the family.
The regular twists bound the height of $`Z(1)/Z(\xi_\iota)`. Here
$`Z(\xi)=\det(\Theta_\xi^*\Theta_\xi)` is the Gram determinant of the images of an orthonormal
basis of the full space of target forms.

:::theorem "long_forms" (lean := "New.Data.integral_forms_long") (leanDocstring := "New.Data.integral_forms_long") (uses := "index_le, covolume_le, admissible_data, target_lattice, main_amount")
:::

:::proof "long_forms" (uses := "long_forms_completion_cost")
The rank hypothesis gives $`d_T-n\le 4d_T/b^2`. The completion term is at most $`d_T b` because
each missing vector costs at most $`2x_1^2b^2+b` and the parameters satisfy
$`4(2x_1^2+b^{-1})\le b`. The chain height contributes another $`d_T b` alongside
$`d_T f a (\log b)^4`. Since $`b\le f a (\log b)^4`, the two terms together fit in the
total error $`3d_T f a (\log b)^4`.
:::
