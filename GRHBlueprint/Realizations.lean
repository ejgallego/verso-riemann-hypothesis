import VersoBlueprint.Realizations.Authoring

namespace GRHBlueprint.Realizations

open Lean Elab Command Informal.Realizations

/-- Nodes with separate Reader statements. -/
def readerLabels : Array Name := #[
  `public_half_plane, `public_dirichlet_zeros, `public_primitive_zeros, `public_rh,
  `public_zeta_zeros, `main_inequality, `short_span, `upper_chain_datum, `one_sided_bound,
  `one_sided_criterion, `short_index, `seesaw_identity, `enough_forms, `good_poincare_spread,
  `long_forms, `chain_determinant_factorization, `exchange_identity, `one_lift_height,
  `eventually_exists_data, `total_remainder_eq, `covolume_add_index_nonneg]

private def project : Name := `GRHBlueprint

private def readerDocument (label : Name) : DocumentKey :=
  ⟨⟨`reader, project⟩, s!"GRHBlueprint/Reader/{label}.txt"⟩

private def statement (label language : Name) : RealizationKey :=
  (⟨label, language⟩ : RealizationKey).forRole `statement

private def readerLink (label : Name) : TranslationKey :=
  ⟨project, label.str "readerCorrespondence"⟩

private def readerClaim (label : Name) : ClaimKey :=
  ⟨readerLink label, `statement⟩

/-- The review of the Reader statement against its compiled Lean declaration for this label. -/
def readerReviewRequirement (label : Name) : RequirementKey :=
  ⟨.claim (readerClaim label), `checkCorrespondence⟩

private def nativeRealization (label : Name) : RealizationKey :=
  let role := if label == `upper_chain_datum then `implementation else `statement
  (⟨label, `lean⟩ : RealizationKey).forRole role

private def claimInterpretation (label : Name) : String :=
  let claim :=
    if label == `upper_chain_datum then
      "The reader text faithfully describes the Lean definition of a chain datum, " ++
        "including its fields and their conditions."
    else "The reader statement faithfully restates the Lean statement (signature, with named propositions unfolded)."
  claim ++ " The adopted Markdown docstring is included as context."

/-- Literal bindings approved by Astra against the compiled declarations and these Reader files. -/
private def reviewedReaders : Array (Name × Informal.Validation.ContentBinding × String) := #[
  (`public_half_plane,
    "vbp-binding-sha256-v3:751e0d14dba41a06cdfe18de1ee8316a98774cebd3fb04fd5078b9a81c27bb62",
    "Unfolded the named proposition and checked the positive modulus, all characters, the strict " ++
    "half-plane, and the sole exception at one for the principal character."),
  (`public_dirichlet_zeros,
    "vbp-binding-sha256-v3:cbea5c0d80e4e11aa93208b41743e14e7bbee973f2bf78336b6b681644e51f06",
    "Unfolded the named proposition and checked all positive moduli, all Dirichlet characters, both " ++
    "strict strip bounds, and the critical-line conclusion."),
  (`public_primitive_zeros,
    "vbp-binding-sha256-v3:f00d9235f39103f3777822b07f6326a889c09051f017adbf7cb7ca16ac97c562",
    "Unfolded the named proposition and checked that primitivity restricts the characters while both " ++
    "strip bounds remain strict."),
  (`public_rh,
    "vbp-binding-sha256-v3:05bd0551b5bd38a58c1e94b6bf365525c08086ab4587e95cf2e96858e19c7f2c",
    "Unfolded Mathlib's Riemann hypothesis and checked its exclusions of one and −2(n + 1) and the " ++
    "critical-line conclusion for all remaining zeros."),
  (`public_zeta_zeros,
    "vbp-binding-sha256-v3:c6880c2501694fce781ef416d764cf8e394252eca9dfb24465e4e44116e7f58c",
    "Unfolded the explicit zeta-zero proposition and checked its exclusions of one and −2(n + 1) and " ++
    "its real-part conclusion."),
  (`main_inequality,
    "vbp-binding-sha256-v3:a0f1726e91b0cfe282e89bb4393a090ac1037cccfee79e6bc88b9c612de4ad99",
    "Checked the admissible parameters and four scale inequalities, the signed prime-sum remainder, " ++
    "and the fifth power of the logarithm in the bound."),
  (`short_span,
    "vbp-binding-sha256-v3:0173b3f6759adb23fb730db8d120c44295e5e64e908354ddf3a87a79688ea108",
    "Checked the complex span, integrality at every prime and place, all elements of the chosen group, " ++
    "and the squared lift-coordinate norm after each field automorphism with its fourth-power error."),
  (`upper_chain_datum,
    "vbp-binding-sha256-v3:177fbc72a0e0fb171819712e8f185089132d3d725fa80c65e608f481cfaa2937",
    "Checked the principal level p₀p₁, vanishing away from Mq, cleared integrality away from q, " ++
    "denominator one, the empty-Q bound for every field automorphism, and joint twisted invariance."),
  (`one_sided_bound,
    "vbp-binding-sha256-v3:14051e8ee2520b07c27c6be7d071672c733da742daae09eb1043071001385616",
    "Checked the positive modulus multiple, the prime congruence, the signed weighted remainder, " ++
    "and the exact constant and exponent of the eventual one-sided bound."),
  (`one_sided_criterion,
    "vbp-binding-sha256-v3:5e27bec944c14470d7310c484182bf81e39a0b78365b8e58bdfa0fb272622611",
    "Checked the positive modulus divisible by eight, the coprime residue class congruent to " ++
    "seven modulo eight, the separate upper bound for each prime in the class, and the strict " ++
    "nonvanishing half-plane with one excluded."),
  (`short_index,
    "vbp-binding-sha256-v3:0b73df26f2e7d041b33f464fd66710349bd7755fa752e75cf4b1d1d639871a4e",
    "Checked the integral ramified source at every prime and place, the freedom to choose a " ++
    "translate for each family member, and the exact logarithmic index budget with a common " ++
    "carrying matrix for all twists allowed at each place."),
  (`seesaw_identity,
    "vbp-binding-sha256-v3:fae8765feca8a6484195506a05838cd9a79bf501864d9d58cf41dcae9972e93b",
    "Checked the Poincaré inputs and the weight-zero tame conditions, that the nonzero scalar " ++
    "precedes the twist, that the chain datum precedes the source form, and that both paths take " ++
    "values on the same final space."),
  (`enough_forms,
    "vbp-binding-sha256-v3:59bd71d3ecb83a415931006b108694f7048660da864dada6791d033cd3276ecc",
    "Checked positivity of the target dimension, the factor 5 d_T log(1 + 2b²) in the budget, and " ++
    "the (1 − 4/b²)d_T bound for the span of normalized images of the ramified source."),
  (`good_poincare_spread,
    "vbp-binding-sha256-v3:56ef2c34e7615f9b66caf0e21d14fb9a5be44d89b3d58b0b16a739194a6d3fbc",
    "Unfolded the spreading condition and checked the full source, the translate of the scaled " ++
    "good projection, and the exact preimage bound with error 3/(16b²)."),
  (`long_forms,
    "vbp-binding-sha256-v3:82e90155d669a224a925f3a1aecb365ee5e93b4f2df2bef0a7f534ccdd732ed7",
    "Checked independence, the near-full dimension threshold, the untwisted Gram determinant and " ++
    "common local carrying bounds, and the normalized lower estimate with index counted twice."),
  (`chain_determinant_factorization,
    "vbp-binding-sha256-v3:c784f6d4ed81e3c8c9a2ad0cd6013dfc46743663f923beea7694cef1fc28bc4e",
    "Checked Gram determinant positivity, the common integer exponent with real half-power, the " ++
    "pairwise L-value ratios inside the target-dimension power, and the single-lift ratios " ++
    "outside it."),
  (`exchange_identity,
    "vbp-binding-sha256-v3:e1d805c312ede451ab22cdf1bbc4207c928e1ca3d9484d6297300943be44593c",
    "Checked the rank, signature, and weight bounds, the order of the Schwartz and scalar " ++
    "witnesses, the tame matching and space-character conditions, and the nonzero squared " ++
    "magnitude with its residue and L-value factors."),
  (`one_lift_height,
    "vbp-binding-sha256-v3:1baf673701f3cf1d55ec14e41641ba31101db18f5e45cf55d0c629c8cadf02ea",
    "Checked the regular family conditions on coprimality, reciprocal critical ratios, and " ++
    "denominators, and the exact height bound for the untwisted-to-twisted Gram determinant ratio " ++
    "at each lift."),
  (`eventually_exists_data,
    "vbp-binding-sha256-v3:4444afee24f92c2bb2053689f3470bc2f253d67ee0f5e2a53a461e858407110d",
    "Checked the parameter and epsilon restrictions, eventual existence at natural cutoffs, the " ++
    "exact floor and slight logarithmic allowances, and all three least choices for the weight, " ++
    "lift count, and rank."),
  (`total_remainder_eq,
    "vbp-binding-sha256-v3:1918c1974879d4de477c40bcd72475a8f9343aafdb62590bf216855221576b42",
    "Checked the signed difference at the two cutoffs with the b-place multiplicity, the " ++
    "modulus-one term with the a-place multiplicity, and the common order a and quadratic prime."),
  (`covolume_add_index_nonneg,
    "vbp-binding-sha256-v3:9f27228262a71fc49a51e60c65489d70799ac0ea1eabee42d564100b77e6b8f2",
    "Checked the basis completion, admissible twists and nonzero Gram volumes, clearing at both " ++
    "conjugate places, and the exact sum of covolume, twice index, completion, and volume height " ++
    "allowances.")]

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
        target := #[{ realization := nativeRealization label },
          { realization := statement label `markdown }] }
    claims := readerLabels.map fun label =>
      { key := readerClaim label,
        interpretation := claimInterpretation label,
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
