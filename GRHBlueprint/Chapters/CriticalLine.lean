import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Realizations.Authoring
import GRHBlueprint.Diagrams
import Statements
import Main

/-
Every statement retains its declaration’s own docstring via `leanDocstring`.
Five public conclusions lead with separately reviewed Verso statements.
Proof prose paraphrases the `--` comments inside each Lean
proof.
Chapter intro: leading module docstring of `New/Main.lean`.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal

-- Link the public theorem's compiled proof to the statement it discharges.
open Lean Elab Command Realizations Translations in
run_cmd liftCoreM do
  let project := `GRHBlueprint
  let base : RealizationBase := ⟨`public_half_plane, project, `lean⟩
  let proof := base.keyFor `proof
  let statement := base.keyFor `statement
  let witness : ObjectKey := ⟨.forSystem `lean project, "LFunction_ne_zero_of_half_lt_re"⟩
  let link : TranslationKey := ⟨project, `halfPlaneProof⟩
  let support : RequirementKey := ⟨.translation link, `nativeSupport⟩
  Realizations.Authoring.configureProject project
  Realizations.Authoring.stage `halfPlaneProof {
    translations := #[{
      key := link
      kind := .proves
      source := #[{ realization := proof }]
      target := #[{ realization := statement }]
      required := #[support] }]
    requirements := #[{
      key := support
      expected := .proves witness
      coverage := .dependencyClosure
      prerequisites := #[⟨.declaration proof witness, `proof⟩] }] }

#doc (Manual) "Zeros on the critical line" =>

The five public theorems record the {bpref "public_half_plane"}[zero-free half-plane], the
{bpref "public_dirichlet_zeros"}[critical-line statement for Dirichlet characters] and its
{bpref "public_primitive_zeros"}[primitive-character specialization], and the Riemann Hypothesis
in {bpref "public_rh"}[Mathlib's form] and as an
{bpref "public_zeta_zeros"}[explicit assertion about zeta zeros]. The Dirichlet critical-line
statements concern the open strip $`0<\operatorname{Re}s<1`. The zeta statements concern zeros
away from $`1` and the trivial zeros $`-2,-4,\ldots`.

The half-plane theorem gives {bpref "grh_half_plane"}[nonvanishing to the right of one half]
whenever $`s\ne 1` or $`\chi` is nonprincipal. The principal character’s $`L`-function has
a pole at $`s=1`. All five conclusions follow from this theorem. In the open strip, the
functional equation carries a zero $`s` of $`L(\cdot,\chi)` to the reflected zero $`1-s` of
$`L(\cdot,\chi^{-1})`. Nonvanishing for both characters shows that both real parts are at most $`1/2`.
Their sum is $`1`, so $`\operatorname{Re}s=1/2`. The character modulo $`1` has $`\zeta` as
its $`L`-function, giving the strip conclusion for zeta as well.

{grh_figure "critical-strip"}

The {bpref "dirichlet_reflection"}[Dirichlet reflection lemma] and the
{bpref "zeta_reflection"}[zeta reflection lemma] use the
{bpref "half_plane_statement"}[half-plane assertion] as a hypothesis. The public statements
apply them with the unconditional half-plane theorem.

:::lemma_ "dirichlet_reflection" (parent := "public_conclusions") (lean := "New.zeros_on_line") (leanDocstring := "New.zeros_on_line") (uses := "half_plane_statement")
:::

:::proof "dirichlet_reflection"
A zero at $`s` in the open strip has positive meromorphic order. For a primitive
character the functional equation preserves that order for the inverse character
at $`1-s`. The completion factors are nonzero and regular in the strip. Passing
to an imprimitive character preserves the order there too, since its additional
Euler factors can vanish only on $`\operatorname{Re}s=0`. Conjugation then gives
a zero of the original character at $`1-\bar s` with the same order.

The {bpref "half_plane_statement"}[half-plane hypothesis] bounds the real
parts of both zeros by $`1/2`. As their real parts sum to $`1`, both equal
$`1/2`. The principal character's simple pole at $`1` has order $`-1` and is
excluded from the nonvanishing hypothesis. See the [primitive functional
equation in the DLMF](https://dlmf.nist.gov/25.15.E5).
:::

:::lemma_ "zeta_reflection" (parent := "public_conclusions") (lean := "New.zeta_zeros_on_line") (leanDocstring := "New.zeta_zeros_on_line") (uses := "half_plane_statement")
:::

:::proof "zeta_reflection" (uses := "dirichlet_reflection")
Use the equivalence between the Riemann Hypothesis and the critical-line assertion for zeta zeros
in the open strip. For such a zero, apply the
{bpref "dirichlet_reflection"}[Dirichlet strip theorem] to the character modulo $`1`. Its
$`L`-function equals $`\zeta`, so the zero has real part $`1/2`.
:::

:::source_document "grh-public-theorems"
%%%
title := "Public GRH theorems (community Lean source, 9b603cc6173)"
kind := .text
textRoot := "riemann-hypothesis"
%%%
:::

:::theorem "public_half_plane" (parent := "public_conclusions") (lean := "LFunction_ne_zero_of_half_lt_re") (leanDocstring := "LFunction_ne_zero_of_half_lt_re") (uses := "half_plane_statement")
%%%
source := {
  document := "grh-public-theorems"
  spans := #[{
    anchor := "LFunction_ne_zero_of_half_lt_re"
    text := some {
      path := "src/Main.lean"
      startLine := 14
      endLine := 17
    }
  }]
}
%%%
For every integer $`N \ge 1`, every Dirichlet character $`\chi` modulo $`N`, and every
$`s \in \mathbb C` with $`\operatorname{Re} s > 1/2`, we have $`L(s, \chi) \ne 0`,
except that we make no assertion at $`s = 1` for the principal character.
:::

:::proof "public_half_plane" (uses := "grh_half_plane")
Use {bpref "grh_half_plane"}[the unconditional half-plane theorem].
:::

:::theorem "public_dirichlet_zeros" (parent := "public_conclusions") (lean := "LFunction_eq_zero_re") (leanDocstring := "LFunction_eq_zero_re")
For every positive modulus $`N` and every Dirichlet character $`\chi` modulo $`N`,
each zero $`s` of $`L(s,\chi)` in the strip $`0<\operatorname{Re}s<1`
lies on the line $`\operatorname{Re}s=1/2`.
:::

:::proof "public_dirichlet_zeros" (uses := "grh_half_plane, dirichlet_reflection")
Apply the {bpref "dirichlet_reflection"}[Dirichlet reflection lemma] to
{bpref "grh_half_plane"}[the half-plane theorem].
:::

The {bpref "public_dirichlet_zeros"}[strip assertion for all characters] specializes to
primitive characters.

:::theorem "public_primitive_zeros" (parent := "public_conclusions") (lean := "LFunction_eq_zero_re_of_isPrimitive") (leanDocstring := "LFunction_eq_zero_re_of_isPrimitive")
For every positive modulus $`N` and every primitive Dirichlet character $`\chi`
modulo $`N`, each complex zero $`s` of $`L(s,\chi)` with $`0<\operatorname{Re}s<1`
has $`\operatorname{Re}s=1/2`.
:::

:::proof "public_primitive_zeros" (uses := "public_dirichlet_zeros")
Apply the {bpref "public_dirichlet_zeros"}[strip theorem for every Dirichlet character] to the
given primitive character.
:::

:::theorem "public_rh" (parent := "public_conclusions") (lean := "riemannHypothesis") (leanDocstring := "riemannHypothesis")
The Riemann hypothesis holds in Mathlib’s formulation. Every zero $`s` of $`\zeta`
other than $`s=1` and the negative even integers $`-2,-4,-6,\ldots`
has $`\operatorname{Re}s=1/2`. Mathlib defines $`\zeta` on all of $`\mathbb C`
and explicitly excludes $`s=1`, where the classical function has its pole.
:::

:::proof "public_rh" (uses := "grh_half_plane, zeta_reflection")
Apply the {bpref "zeta_reflection"}[zeta reflection lemma] to
{bpref "grh_half_plane"}[the half-plane theorem].
:::

:::theorem "public_zeta_zeros" (parent := "public_conclusions") (lean := "riemannZeta_eq_zero_re") (leanDocstring := "riemannZeta_eq_zero_re")
Every zero $`s` of the Riemann zeta function $`\zeta` other than $`s=1` and the
trivial zeros $`-2,-4,-6,\ldots` has $`\operatorname{Re}s=1/2`.
:::

:::proof "public_zeta_zeros" (uses := "public_rh")
Use the {bpref "public_rh"}[Mathlib Riemann Hypothesis theorem], whose conclusion is precisely the
explicit zeta-zero statement.
:::
