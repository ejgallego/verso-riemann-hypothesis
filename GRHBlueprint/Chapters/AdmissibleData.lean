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
%%%
htmlSplit := .never
%%%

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

:::definition "sparse_place_set" (lean := "New.Parameters.IsSparse") (leanDocstring := "New.Parameters.IsSparse")
:::

:::definition "admissible_data" (lean := "New.Data") (leanDocstring := "New.Data") (uses := "sparse_place_set")
:::

:::definition "target_lattice" (lean := "New.Data.targetLattice") (leanDocstring := "New.Data.targetLattice") (uses := "twisted_lattice, admissible_data")
:::


# Existence at large scales

The construction starts with the integer cut-off $`x` and $`W=x^{\varepsilon/6}`.
The least eligible powers of two and three fix the ranks and hence the field. The next steps
choose the $`b`-places and the three level primes with their prescribed norms.

:::lemma_ "exists_sparse_places" (lean := "New.Parameters.exists_isSparse") (leanDocstring := "New.Parameters.exists_isSparse") (uses := "sparse_place_set")
:::

:::proof "exists_sparse_places"
Choose a power of two $`H` with $`H^n \le 2^s/W < (2H)^n`. The size constraints give
$`H\le W` and leave room for a Behrend set of exponents for the places
$`-g^e`, where $`g` is the place of $`1+3l_0q_0`. These places are distinct and of class
$`-1` modulo $`q_0`. For the prime $`2`, reduction modulo $`3l_0` rules out the prescribed ratios
by the order of $`4`. For an odd prime, two such ratios give a weighted linear relation
among three exponents modulo the order of $`g` in the $`2`-part. The Behrend property forces
the exponents to coincide, which contradicts the order bound for the prime.
The lower bound on $`H^n` gives the stated size.
:::

:::lemma_ "construct_admissible_choices" (lean := "New.Parameters.IsLargeScale.exists_isAdmissibleData") (leanDocstring := "New.Parameters.IsLargeScale.exists_isAdmissibleData")
:::

:::proof "construct_admissible_choices" (uses := "sparse_place_set, exists_sparse_places")
Choose the ranks, the tower exponent and the least eligible multiple $`b`. The rank bounds
let the sparse-place construction apply to all primes up to $`kt`, and $`W^6\le\log b` gives
the required count. The window hypothesis supplies enough split primes in disjoint
windows for the class-group pigeonhole argument in $`K`. Two prime ideals from distinct
primes have principal product, giving $`\alpha\bar\alpha=p_0p_1`.
For $`N`, start the window at $`\log N_-` and use $`W\le\sqrt{\log b}`. The congruence
$`N\equiv1\pmod{4}` makes $`N` a sum of two squares and hence the norm of an integer in $`E`.
:::

:::theorem "prime_windows" (lean := "New.exists_prime_modEq_one_log_mem") (leanDocstring := "New.exists_prime_modEq_one_log_mem")
:::

:::proof "prime_windows"
Set $`X=\sqrt W` and $`q=M^k`. Use the von Mangoldt Dirichlet series for class $`1` modulo $`q`
with its pole removed by multiplication by $`z` at $`s=1+z`. Subtract $`z` times the part
below $`e^U` and divide by the exponential factor from Newman's contour estimate.
If the window contains no prime, the resulting function has norm at most $`3U` on
$`|z|=1/X`. The maximum modulus principle transfers that bound to $`z=0`, where the norm is
$`e^{X/4-2}/\varphi(q)`. Since $`U` and $`q` are bounded by powers of $`X`, this is impossible
for large $`X`.
:::

:::theorem "eventually_exists_data" (lean := "New.eventually_exists_data") (leanDocstring := "New.eventually_exists_data") (uses := "admissible_data")
:::

:::proof "eventually_exists_data" (uses := "construct_admissible_choices, prime_windows")
For large $`x`, the scale $`W=x^{\varepsilon/6}` satisfies the large-scale inequalities.
The prime-window estimate supplies primes congruent to $`1` in the required ranges of
logarithms and moduli. Apply the construction, then transfer its choices to the fields of
$`D` using the bounds for the floor of $`e^W` and for the least multiple above $`e^{W^6}`.
Substituting $`W^6=x^\varepsilon` gives the stated bounds on the logarithms.
:::
