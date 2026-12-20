import Verso
import VersoManual
import VersoBlueprint
import GRHBlueprint.Diagrams
import Main

/-
Each declaration retains its docstring. The existence theorem leads with
a reviewed Verso statement. Proof prose follows comments in the Lean proofs.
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

Fix a positive multiple $`q_0` of $`18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11` and a prime
$`d \equiv q_0/2 - 1 \pmod{q_0}`. These parameters form $`P` and determine $`K = \mathbb{Q}(\sqrt{-d})`.
As the integer cut-off $`x` grows, the {bpref "admissible_data"}[admissible data] $`D` specify
the scales, ranks, levels and weights, and the extension $`E=K(\zeta)` with $`\zeta` of order $`q_1`.
The number $`m` of lifts is a power of $`2`, and the rank $`r` is a power of $`3`.

In the identification of the infinite places with $`(\mathbb{Z}/q_1\mathbb{Z})^\times`,
the $`a`-places are those of class $`1` modulo $`q_0`. The $`b`-places form a
{bpref "sparse_place_set"}[sparse subset] of class $`-1`. They have weight $`b=a/x`, and all
other places have weight $`a/x_1`, using integer division. These two weight values lead to the
two cut-offs in the {bpref "total_remainder_eq"}[formula for the total remainder].

The divisibility $`q_1 x_1\mid b` makes the weight $`a/x_1` an exact quotient. The
positive-part factor for that weight therefore cuts off at $`x_1` exactly.

{grh_figure "places"}

The lifts $`\Theta_\vartheta` make the space of target forms a {bpref "twisted_lattice"}[twisted lattice].
This uses the inner products, the action of field automorphisms on the coordinates for the
trivial twist, and the integral modules of algebraic forms.
A target form is {bpref "integral_vectors"}[integral] at a pair above $`\ell` if its lifts are
integral for every allowed twist. Here $`\vartheta` is an $`m`-fold twist and it is allowed at
$`\ell` when the norm of its modulus is prime to $`\ell`. This
{bpref "target_lattice"}[target lattice] is shared by the
{bpref "short_index"}[upper index bound of Theorem A] and the
{bpref "long_forms"}[lower bound of Theorem C].

:::definition "sparse_place_set" (lean := "New.Parameters.IsSparse") (leanDocstring := "New.Parameters.IsSparse") (parent := "data_and_prime_sums")
:::

:::definition "admissible_data" (lean := "New.Data") (leanDocstring := "New.Data") (uses := "sparse_place_set") (parent := "data_and_prime_sums")
:::

:::definition "target_lattice" (lean := "New.Data.targetLattice") (leanDocstring := "New.Data.targetLattice") (uses := "twisted_lattice, admissible_data") (parent := "data_and_prime_sums")
:::


# Existence at large scales

The {bpref "eventually_exists_data"}[large-scale existence theorem] starts with the integer
cut-off $`x` and $`W=x^{\varepsilon/6}`. The least eligible powers of two and three fix the
ranks and hence the field. The next steps choose the $`b`-places and three level primes in
their prescribed ranges, with $`p_0p_1` for the principal level and $`N` for the source level.

:::lemma_ "exists_sparse_places" (lean := "New.Parameters.exists_isSparse") (leanDocstring := "New.Parameters.exists_isSparse") (uses := "sparse_place_set") (parent := "data_and_prime_sums")
:::

:::proof "exists_sparse_places"
Identify the infinite places with the units modulo $`q_1`. The sparse-exponent
construction gives a family of unit labels of class $`-1` modulo $`q_0` whose
cardinality times $`W^6` is at least the tower degree. Since $`n>0`, write $`n=n_0+1`.
The hypotheses $`2^s\le W^n` and $`W\ge1` give $`2^s\le W^{n_0+2}`,
as required by the construction. Pull the labels back along the multiplicative equivalence. This preserves
their number and their class. A forbidden pair of ratios among the places would give the
same pair among their labels after reduction modulo the prime-to-$`\ell` part of $`q_1`,
contradicting sparsity.
:::

:::lemma_ "construct_admissible_choices" (lean := "New.Parameters.IsLargeScale.exists_isAdmissibleData") (leanDocstring := "New.Parameters.IsLargeScale.exists_isAdmissibleData") (parent := "data_and_prime_sums")
:::

:::proof "construct_admissible_choices" (uses := "sparse_place_set, exists_sparse_places")
Choose the ranks, the tower exponent and the least eligible multiple $`b`. The rank bounds
let the {bpref "exists_sparse_places"}[sparse-place construction] apply to all primes up to $`kt`, and $`W^6\le\log b` gives
the required count. The window hypothesis supplies enough split primes in disjoint
windows for the class-group pigeonhole argument in $`K`. Two prime ideals from distinct
primes have principal product, giving $`\alpha\bar\alpha=p_0p_1`.
For $`N`, start the window at $`\log N_-` and use $`W\le\sqrt{\log b}`. The congruence
$`N\equiv1\pmod{4}` makes $`N` a sum of two squares and hence the norm of an integer in $`E`.
:::

:::theorem "prime_windows" (lean := "New.exists_prime_modEq_one_log_mem") (leanDocstring := "New.exists_prime_modEq_one_log_mem") (parent := "data_and_prime_sums")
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

:::theorem "eventually_exists_data" (lean := "New.eventually_exists_data") (leanDocstring := "New.eventually_exists_data") (uses := "admissible_data") (parent := "data_and_prime_sums")
Fix a positive multiple $`q_0` of $`18480`, a prime $`d\equiv q_0/2-1\pmod{q_0}`
and a real $`0<\varepsilon<1/100`. For every sufficiently large natural number
$`x` there are admissible data with first cut-off $`x` and the following choices.

The second cut-off is $`x_1=\lfloor\exp(x^{\varepsilon/6})\rfloor`.
The weight $`b` is the least multiple of $`q_1x_1` strictly above
$`\exp(x^\varepsilon)`. The number $`m` of lifts is the least power of $`2`
at least $`\sqrt x`, and the target Hermitian rank $`r` is the least power
of $`3` at least $`x^5`.

Here $`q_1` is the order of the chosen root of unity $`\zeta_{q_1}`.
The tower exponent $`s` satisfies $`2^s=m^{22}` and
$$`q_1=q_0\cdot 3^{\lfloor\log_3 s\rfloor+5}\cdot 2^s.`
The cut-offs and weight satisfy
$$`\begin{aligned}
\log x_1&\ge x^{\varepsilon/6}-1,\\
x^\varepsilon&\le\log b\le x^\varepsilon+1,\\
(\log b)^{100}&\le x,\\
x^{1000}&\le x_1,\qquad x_1^{100}\le b.
\end{aligned}`

The data include a sparse set of infinite places in class $`-1` modulo
$`q_0` with at least $`(q_1/q_0)/\log b` places. The principal level primes
$`p_0\ne p_1` lie in $`[b^{10},b^{11}]` and the source level prime $`N` lies
in its prescribed logarithmic interval. All three are $`1` modulo $`q_2^2`,
where $`q_2=(q_0d)^{s+6}`. We have $`p_0p_1=\alpha\bar\alpha` for an algebraic
integer $`\alpha` in $`K=\mathbb Q(\sqrt{-d})` and $`N=\beta\bar\beta` for
an algebraic integer $`\beta` in $`E=K(\zeta_{q_1})`.
:::

:::proof "eventually_exists_data" (uses := "construct_admissible_choices, prime_windows")
For large $`x`, the scale $`W=x^{\varepsilon/6}` satisfies the large-scale inequalities.
The {bpref "prime_windows"}[prime-window estimate] supplies primes congruent to $`1` in the
required ranges of logarithms and moduli. Apply the
{bpref "construct_admissible_choices"}[construction of the admissible choices] and record
those choices in
$`D` using the bounds for the floor of $`e^W` and for the least multiple above $`e^{W^6}`.
Substituting $`W^6=x^\varepsilon` gives the stated bounds on the logarithms.
:::
