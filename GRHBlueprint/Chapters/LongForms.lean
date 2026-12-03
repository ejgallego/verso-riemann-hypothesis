import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Integral forms are long" =>

Theorem C gives a lower bound for $`c+2\delta` when an independent family spans almost all
of the target. Here $`c` bounds the logarithm of the squared covolume and corresponds to
$`V` in the overview. The parameter $`\delta` bounds the logarithmic index.
Theorem C supplies the lower side of
{bpref "main_inequality"}[the comparison with Theorems A and B], with the
{bpref "main_amount"}[main amount] as its leading term.

Fix {bpref "admissible_data"}[admissible data] and let $`d_T` be the complex dimension of the target
forms. The {bpref "target_lattice"}[target twisted lattice] assigns the chain of theta lifts
$`\Theta_\xi` to each $`m`-fold twist $`\xi`. At a pair $`\iota\mid\ell` of a prime $`\ell` and an
isomorphism $`\iota:\mathbb{C}\simeq\overline{\mathbb{Q}}_\ell`, a twist is allowed if the norm of
its modulus is prime to $`\ell`.

An {bpref "index_le"}[index bound] $`\delta` provides losses $`\delta_\ell\ge 0`, one for each prime,
with $`\sum_{\ell\in U}\delta_\ell\log\ell\le\delta` for every finite set $`U` of primes. At each
$`\iota\mid\ell` choose an $`n\times n` matrix $`u` over the valuation ring $`\mathcal{O}_\iota`
with $`\ell^{-\delta_\ell}\le\|\iota(\det u)\|_\ell`. Every row combination $`\sum_k u_{ik}y_k`
then has integral lift at $`\iota` for every twist allowed at $`\ell`. A
{bpref "covolume_le"}[covolume bound] $`c` means that for every field automorphism $`\sigma` of
$`\mathbb{C}`, the Gram determinant of the $`\sigma`-transformed coordinate vectors of the
untwisted lifts $`\Theta_1 y_i` has absolute value at most $`e^c`. Their pairings use the lattice’s
rational Gram matrix.

The Gram determinant of a lifted full basis is the product of the lift's volume and the Gram
determinant of the basis in the target space. Taking the ratio at two twists cancels the
basis determinant. This is how a height estimate for the whole lift can control the completed
family.

To compare twisted and untwisted covolumes, first use
{bpref "auxiliary_forms_span"}[auxiliary forms] to complete the family. Take
{bpref "regular_twists_exist"}[regular twists] $`\xi_\iota` so that the
{bpref "chain_determinant_inverse_height"}[inverse ratio estimate] controls the height of
$`Z(1)/Z(\xi_\iota)`. The {bpref "chain_determinant"}[chain determinant]
$`Z(\xi)=\det(\Theta_\xi^*\Theta_\xi)` is the Gram determinant of the images of an orthonormal basis
of the full target space. The auxiliary forms supply the missing vectors, and the height
estimate controls the determinant ratio. Both enter the
{bpref "long_forms_completion_cost"}[bound with an explicit completion cost].

{grh_figure "long-forms"}

:::theorem "long_forms" (parent := "determinant_bound") (lean := "New.Data.integral_forms_long") (leanDocstring := "New.Data.integral_forms_long") (uses := "index_le, covolume_le, admissible_data, target_lattice, main_amount")
:::

:::proof "long_forms" (uses := "long_forms_completion_cost")
The [completion figure](Integral-forms-are-long/#grh-figure-long-forms) shows how the
given independent family is extended to a basis. Apply the
{bpref "long_forms_completion_cost"}[bound with an explicit completion cost]. The rank
hypothesis gives $`d_T-n\le 4d_T/b^2`. Each missing vector costs at most $`2x_1^2b^2+b`, and the
parameter inequality $`4(2x_1^2+b^{-1})\le b` caps the total completion cost at $`d_T b`. The
{bpref "chain_determinant_inverse_height"}[chain height estimate] contributes another $`d_T b`
alongside $`d_T f a (\log b)^4`. By $`b\le f a (\log b)^4`, the full error is at most
$`3d_T f a (\log b)^4`.
:::
