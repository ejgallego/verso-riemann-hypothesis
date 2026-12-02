import VersoBlueprint.Realizations.Authoring

namespace GRHBlueprint.Realizations

open Lean Elab Command Informal.Realizations

/-- Nodes with a separate reader statement in the realization pilot. -/
def readerLabels : Array Name := #[
  `public_half_plane, `public_dirichlet_zeros, `public_primitive_zeros,
  `public_rh, `public_zeta_zeros, `main_inequality, `short_span, `upper_chain_datum]

private def project : Name := `GRHBlueprint

private def readerDocument (label : Name) : DocumentKey :=
  ⟨⟨`reader, project⟩, s!"GRHBlueprint/Reader/{label}.txt"⟩

private def statement (label language : Name) : RealizationKey :=
  (⟨label, language⟩ : RealizationKey).forRole `statement

private def readerLink (label : Name) : TranslationKey :=
  ⟨project, label.str "readerCorrespondence"⟩

private def readerClaim (label : Name) : ClaimKey :=
  ⟨readerLink label, `statement⟩

/-- The review of the particular Reader–Markdown correspondence for this label. -/
def readerReviewRequirement (label : Name) : RequirementKey :=
  ⟨.claim (readerClaim label), `checkCorrespondence⟩

/-- Literal bindings approved by Astra against the compiled statements and these Reader files. -/
private def reviewedReaders : Array (Name × Informal.Validation.ContentBinding × String) := #[
  (`public_half_plane,
    "vbp-binding-sha256-v3:b1160c69a06cd19063b37cab263649eaa97de36253f3183a46c04f1ab7dcc4d0",
    "Checked the positive modulus, all characters, the strict half-plane, " ++
    "and the sole excluded point at one for the principal character."),
  (`public_dirichlet_zeros,
    "vbp-binding-sha256-v3:92e14fb7ee9ad1b82635bfca96cddc4504e305e9193baf5708a3247addb66da4",
    "Checked both strict strip bounds and the conclusion for all Dirichlet characters."),
  (`public_primitive_zeros,
    "vbp-binding-sha256-v3:65477cde9e6f026b4db271e890d0880e7153c41734e4b62080d20436e4f745b0",
    "Checked that primitivity restricts the characters and both strip bounds remain strict."),
  (`public_rh,
    "vbp-binding-sha256-v3:4a59d27aa0b8ceed335bfdfca65d9c3fb6be3122b4abf655b220b7c9d7921a5a",
    "Unfolded Mathlib's proposition and checked both exclusions, at one and at −2(n + 1)."),
  (`public_zeta_zeros,
    "vbp-binding-sha256-v3:1a8b6a76f3d68d70f7aaade08c6dd49801dfbc9bedd7cf12715a462e0f4a7d06",
    "Checked the explicit zeta-zero proposition and its exclusions of one and −2(n + 1)."),
  (`main_inequality,
    "vbp-binding-sha256-v3:fb112fe200f5cb2ea9e7be3b75f0b759e2e6d61d05ab2be1cfd5d165750b828f",
    "Checked the signed remainder, the fifth power of the logarithm, " ++
    "and the four scale conditions on admissible data."),
  (`short_span,
    "vbp-binding-sha256-v3:26b779f14def2e899b9a60d08497aaa298b6c59d4d8aadec091f0ed5e27f876e",
    "Checked the complex span, integrality at every prime and place, all translations " ++
    "and field automorphisms, and the squared norm with its fourth-power error."),
  (`upper_chain_datum,
    "vbp-binding-sha256-v3:1ffc536803728432bf8c2da7af1068d3ec70aa2c48d0a5c31b9b59d30625daee",
    "Checked the support restriction, cleared integrality, denominator one, " ++
    "the empty-ramification bound for every field automorphism, and joint twisted invariance.")]

private def readerReviewId (label : Name) : Name :=
  label.str "astraReaderReview"

run_cmd liftCoreM do
  Authoring.configureProject project
  Authoring.stage `readerStatements {
    sources := readerLabels.map readerDocument
    realizations := readerLabels.map fun label =>
      let doc := readerDocument label
      { key := statement label `reader, context := doc.context, role := `statement,
        documents := #[doc] }
    translations := readerLabels.map fun label =>
      { key := readerLink label, kind := `correspondence,
        source := #[{ realization := statement label `reader }],
        target := #[{ realization := statement label `markdown }] }
    claims := readerLabels.map fun label =>
      { key := readerClaim label,
        interpretation := "The reader statement faithfully restates the adopted Lean docstring.",
        required := #[readerReviewRequirement label] }
    requirements := readerLabels.map fun label =>
      { key := readerReviewRequirement label, expected := .review `mathematicalCorrespondence `Astra } }

  Authoring.stage `readerReviews {
    reviews := reviewedReaders.map fun (label, binding, explanation) =>
      { id := readerReviewId label, requirement := readerReviewRequirement label, binding,
        observation := {
          criterion := `mathematicalCorrespondence
          reviewer := `Astra
          outcome := .passed
          explanation } }
    reviewSelections := reviewedReaders.map fun (label, _, _) =>
      { requirement := readerReviewRequirement label, judgment := some (readerReviewId label) } }

end GRHBlueprint.Realizations
