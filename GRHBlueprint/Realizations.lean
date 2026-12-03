import VersoBlueprint.Realizations.Authoring

namespace GRHBlueprint.Realizations

open Lean Elab Command Informal.Realizations

/-- Nodes with separate Reader statements. -/
def readerLabels : Array Name := #[
  `public_half_plane, `public_dirichlet_zeros, `public_primitive_zeros, `public_rh,
  `public_zeta_zeros, `main_inequality, `short_span, `upper_chain_datum, `one_sided_bound,
  `one_sided_criterion, `short_index, `seesaw_identity, `enough_forms, `good_poincare_spread,
  `long_forms, `chain_determinant_factorization, `exchange_identity, `one_lift_height,
  `eventually_exists_data, `total_remainder_eq, `covolume_add_index_nonneg,
  `integral_prime_remainder, `polar_prime_remainder, `prime_remainder_window,
  `height_volume_div, `colength_of_det]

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
    "vbp-binding-sha256-v3:1cb146e5e9c4ac58e02bbe6b3c089d88fb06c7e8589048a003aa48ad1e538b5c",
    "Checked the congruence for the prime d, the centering at c_q(d), and the coefficient " ++
    "128φ(q₀) + 32 and exponent −1/2 + ε on the real tail."),
  (`one_sided_criterion,
    "vbp-binding-sha256-v3:978681363db20cb23a8471cdf88d357b6ac8b35d7ecf56a8b40a918fb9230da4",
    "Checked that both A and the real-tail threshold may depend on the prime d. The conclusion " ++
    "covers every character modulo q₀ and excludes ρ = 1 throughout the strict half-plane Re ρ > " ++
    "β."),
  (`short_index,
    "vbp-binding-sha256-v3:0b73df26f2e7d041b33f464fd66710349bd7755fa752e75cf4b1d1d639871a4e",
    "Checked the integral ramified source at every prime and place, the freedom to choose a " ++
    "translate for each family member, and the exact logarithmic index budget with a common " ++
    "carrying matrix for all twists allowed at each place."),
  (`seesaw_identity,
    "vbp-binding-sha256-v3:0d3c700720a881b24e018ff857349fde323f505d357f215bea3abb05a19e798a",
    "Checked the Poincaré choices, allowable twists, one scalar shared across twists, and the " ++
    "twist-dependent chain datum and equality for every ramified source form."),
  (`enough_forms,
    "vbp-binding-sha256-v3:59bd71d3ecb83a415931006b108694f7048660da864dada6791d033cd3276ecc",
    "Checked positivity of the target dimension, the factor 5 d_T log(1 + 2b²) in the budget, and " ++
    "the (1 − 4/b²)d_T bound for the span of normalized images of the ramified source."),
  (`good_poincare_spread,
    "vbp-binding-sha256-v3:56ef2c34e7615f9b66caf0e21d14fb9a5be44d89b3d58b0b16a739194a6d3fbc",
    "Unfolded the spreading condition and checked the full source, the translate of the scaled " ++
    "good projection, and the exact preimage bound with error 3/(16b²)."),
  (`long_forms,
    "vbp-binding-sha256-v3:72961baa16b301ac5199e0c5aea87907babc3b5f1b769d216cb9e441c4c3576e",
    "Checked the near-full dimension and independence hypotheses, the conjugate Gram " ++
    "determinants, and a single carrying matrix at each place for every allowed twist. " ++
    "Substitution of M and S gives d_T(M − 3S) ≤ c + 2δ."),
  (`chain_determinant_factorization,
    "vbp-binding-sha256-v3:e5a662e91bda79deca60d1eddb75e2f00ce3b7157f530df6e73042476c6ac8e4",
    "Unfolded both Gram determinants and the quotient ratios. Checked positivity at the actual " ++
    "twist ξʲ, the common integer exponent with real half-power, the pairwise factors inside the " ++
    "target-dimension power, and the single-lift ratios outside it."),
  (`exchange_identity,
    "vbp-binding-sha256-v3:3584aefadee96fc343ff997e4a353789f4dcbedd1982d20ea88f8ecfbd7b594c",
    "Checked the signed ranks and weights, the Schwartz vectors chosen before the modulus, and " ++
    "the nonzero scalar shared by all matched residue functions for that modulus and character. " ++
    "Its squared magnitude uses the distinct residue-field sizes and the partial Hecke factors."),
  (`one_lift_height,
    "vbp-binding-sha256-v3:044f04a4606f56bffcd4766d6fd2fdd74d941fb243cfcf71ac6fa90315ee3a0c",
    "Checked 1 ≤ z ≤ 5r, z ≤ c(τ) ≤ 4b, exact ramification at the chosen places, and both " ++
    "regularity estimates for denominators. Unfolding the single lift gives the height bound for " ++
    "Zⱼ(1)/Zⱼ(ξ_ι^j)."),
  (`eventually_exists_data,
    "vbp-binding-sha256-v3:4a8cf9d87982b6d8196b2e4e85acd286da5d370b6a0132c3a3f8939b099c9934",
    "Checked the floor at the second cut-off, all three least choices, the five scale " ++
    "inequalities, and the tower relation 2^s = m^22 against the data fields."),
  (`total_remainder_eq,
    "vbp-binding-sha256-v3:5d71014458e65eb513603e11505ffa909c9b0c7687d25cd2e925d356840d5083",
    "Checked the local cut-offs and weights, the translating class, and the signs and " ++
    "multiplicities of the centered remainders for the same prime d."),
  (`covolume_add_index_nonneg,
    "vbp-binding-sha256-v3:eda8e2257533e5b4953196af20305c9339319f0d44d97e247d716b719c8582cd",
    "Checked the joint basis, the untwisted injection, and the same clearing scalar at conjugate " ++
    "places. The reciprocal squared norms and volume ratios have separate height bounds, and the " ++
    "two completion costs are multiplied by n′."),
  (`integral_prime_remainder,
    "vbp-binding-sha256-v3:d2aea1abb7e9bd1ef6e72ad5f81a83e0a80335af8f062e1bb1cfd55e6ef689a1",
    "Checked the odd prime and coprimality hypotheses, the strict half-plane Re s > 1, and the " ++
    "Laplace kernel with its shift. Unfolded the signed remainder and logarithmic-derivative mean " ++
    "to verify the divisions by s and s − 1 and the placement of the centering term."),
  (`polar_prime_remainder,
    "vbp-binding-sha256-v3:7dfddaf4d7851371850206ab665db31b996c5d0a4af25b6dff204792b01d8574",
    "Unfolded the polar-function predicate to check absolute convergence to the right of two, " ++
    "meromorphic continuation to the right of zero, and at most simple poles. Checked removal at " ++
    "one and the signed difference of zero orders with denominator φ(q)ρ(1 − ρ)."),
  (`prime_remainder_window,
    "vbp-binding-sha256-v3:a8f9841e944fa01c559c0e5de1a4d9ffec10482fa521fbb57a7efc2528f6a344",
    "Checked the real cut-off 0 < y ≤ A, the positive-part kernel and normalization by A, and the " ++
    "exact main terms. Unfolded the centering constant for any prime d and positive modulus q."),
  (`height_volume_div,
    "vbp-binding-sha256-v3:c69fcb7d343d0d57dd808ba2168f3bc5359b4b229e6f00dbf05e2e54b190b2e0",
    "Unfolded the covolume, index, and height predicates. Checked the full basis for the " ++
    "covolume, the original family for the logarithmic index, and the same clearing scalar at the " ++
    "two conjugate places. Verified the forward ratio and its height bound, including the " ++
    "zero-volume convention."),
  (`colength_of_det,
    "vbp-binding-sha256-v3:3ed6a5d886042d91aa6b863d26fcdd54ba02af76db15efb0ff4f468451778aae",
    "Unfolded total divisibility and colength divisibility. Checked that det A divides z, that " ++
    "the image of A lies in L, and that every finite family admits a carrying matrix of the " ++
    "family's size whose determinant divides z.")]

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
