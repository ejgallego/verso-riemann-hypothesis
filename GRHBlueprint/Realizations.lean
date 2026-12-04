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
    "vbp-binding-sha256-v3:7f2e730fe6dfc11345a338ffd67fc0c084ea620c1c5c525399ce09dac4527524",
    "Checked the admissible parameters and four scale inequalities, the signed prime-sum remainder, " ++
    "and the fifth power of the logarithm in the bound."),
  (`short_span,
    "vbp-binding-sha256-v3:7c7fa9f8fb3c8308a8a58898a86f722296c3bb00e78f84ca4d44ff866e3d6215",
    "Checked the complex span, integrality at every prime and place, all elements of the chosen group, " ++
    "and the squared lift-coordinate norm after each field automorphism with its fourth-power error."),
  (`upper_chain_datum,
    "vbp-binding-sha256-v3:62779cdb87ad6e116772a3e27afae2c129c339622f3857c2b797d5c533cf8dd2",
    "Checked the principal level p₀p₁, vanishing away from Mq, cleared integrality away from q, " ++
    "denominator one, the empty-Q bound for every field automorphism, and joint twisted invariance."),
  (`one_sided_bound,
    "vbp-binding-sha256-v3:26ccdc5267a8686b521a18086ff220654ec9056792d3c26b297bd8854129200a",
    "Checked the congruence for the prime d, the centering at c_q(d), and the coefficient " ++
    "128φ(q₀) + 32 and exponent −1/2 + ε on the real tail."),
  (`one_sided_criterion,
    "vbp-binding-sha256-v3:d4de1e6d43bba69868d00c39e484e5bf7f5ce931c2f6fa454c41aaa6f9a8f135",
    "Checked that both A and the real-tail threshold may depend on the prime d. The conclusion " ++
    "covers every character modulo q₀ and excludes ρ = 1 throughout the strict half-plane Re ρ > " ++
    "β."),
  (`short_index,
    "vbp-binding-sha256-v3:b080d7e7f7fafef91fb6e506fc35e4102b7a5062da040f3f3dcd5a78f07ea093",
    "Checked the integral ramified source at every prime and place, the freedom to choose a " ++
    "translate for each family member, and the exact logarithmic index budget with a common " ++
    "carrying matrix for all twists allowed at each place."),
  (`seesaw_identity,
    "vbp-binding-sha256-v3:c7c687811801b758bf782293562b0537d6972000a0ea3fd979634ca44ece7fe7",
    "Checked the Poincaré choices, allowable twists, one scalar shared across twists, and the " ++
    "twist-dependent chain datum and equality for every ramified source form."),
  (`enough_forms,
    "vbp-binding-sha256-v3:68b6f31952e618e94e6805f447f878509aa5e989ce59e2e0ec8e5dd9e05232bf",
    "Checked positivity of the target dimension, the factor 5 d_T log(1 + 2b²) in the budget, and " ++
    "the (1 − 4/b²)d_T bound for the span of normalized images of the ramified source."),
  (`good_poincare_spread,
    "vbp-binding-sha256-v3:e331d8ac335574270a61b0cd20dc6e43b1ba037002e00f04671f86d7f8bfa434",
    "Unfolded the spreading condition and checked the full source, the translate of the scaled " ++
    "good projection, and the exact preimage bound with error 3/(16b²)."),
  (`long_forms,
    "vbp-binding-sha256-v3:c9edd20b6d1d1f3493f5d92324c366fa01ede782806dafe2867b59459064b8a7",
    "Checked the near-full dimension and independence hypotheses, the conjugate Gram " ++
    "determinants, and a single carrying matrix at each place for every allowed twist. " ++
    "Substitution of M and S gives d_T(M − 3S) ≤ c + 2δ."),
  (`chain_determinant_factorization,
    "vbp-binding-sha256-v3:428b00638b4d61e1f1e027516eb70d4f4819466234caf17bfb36b2e3a26b4850",
    "Unfolded both Gram determinants and the quotient ratios. Checked positivity at the actual " ++
    "twist ξʲ, the common integer exponent with real half-power, the pairwise factors inside the " ++
    "target-dimension power, and the single-lift ratios outside it."),
  (`exchange_identity,
    "vbp-binding-sha256-v3:bcabb13a1ba3daefb5c27fdeb388488eec8e33ce227434319a577c39003f919f",
    "Checked the signed ranks and weights, the Schwartz vectors chosen before the modulus, and " ++
    "the nonzero scalar shared by all matched residue functions for that modulus and character. " ++
    "Its squared magnitude uses the distinct residue-field sizes and the partial Hecke factors."),
  (`one_lift_height,
    "vbp-binding-sha256-v3:37c7a5ad3fc6bb290b2e92946a4419d3c614db86195354e81d0975e4110acc11",
    "Checked 1 ≤ z ≤ 5r, z ≤ c(τ) ≤ 4b, exact ramification at the chosen places, and both " ++
    "regularity estimates for denominators. Unfolding the single lift gives the height bound for " ++
    "Zⱼ(1)/Zⱼ(ξ_ι^j)."),
  (`eventually_exists_data,
    "vbp-binding-sha256-v3:53a50f5327d9b3f42da4f3a8f335ba836344a52df1177398ab4b49665019e43c",
    "Checked the floor at the second cut-off, all three least choices, the five scale " ++
    "inequalities, and the tower relation 2^s = m^22 against the data fields."),
  (`total_remainder_eq,
    "vbp-binding-sha256-v3:3d20e3583ee4829c5a6a1b51e83c3fea5ddd4913b2ef1b4cd13df7e312e807d4",
    "Checked the local cut-offs and weights, the translating class, and the signs and " ++
    "multiplicities of the centered remainders for the same prime d."),
  (`covolume_add_index_nonneg,
    "vbp-binding-sha256-v3:ce34700907906bed93f45856c31d3e59c36abfb57e1fce5a0c357885b89af2ee",
    "Checked the joint basis, the untwisted injection, and the same clearing scalar at conjugate " ++
    "places. The reciprocal squared norms and volume ratios have separate height bounds, and the " ++
    "two completion costs are multiplied by n′."),
  (`integral_prime_remainder,
    "vbp-binding-sha256-v3:994829c26397b939ec86f3a04db39e143581683f0bd6c626deced35fe603080b",
    "Checked the odd prime and coprimality hypotheses, the strict half-plane Re s > 1, and the " ++
    "Laplace kernel with its shift. Unfolded the signed remainder and logarithmic-derivative mean " ++
    "to verify the divisions by s and s − 1 and the placement of the centering term."),
  (`polar_prime_remainder,
    "vbp-binding-sha256-v3:39d4323807dec119ed17d80c500d6b8d430625d4f971c9ee378c6f466d7f8440",
    "Unfolded the polar-function predicate to check absolute convergence to the right of two, " ++
    "meromorphic continuation to the right of zero, and at most simple poles. Checked removal at " ++
    "one and the signed difference of zero orders with denominator φ(q)ρ(1 − ρ)."),
  (`prime_remainder_window,
    "vbp-binding-sha256-v3:97923a10df4c89644911402a9615c76f79fd5ad1cab8d573c5f0574207acd016",
    "Checked the real cut-off 0 < y ≤ A, the positive-part kernel and normalization by A, and the " ++
    "exact main terms. Unfolded the centering constant for any prime d and positive modulus q."),
  (`height_volume_div,
    "vbp-binding-sha256-v3:065c39f363d773fc848e9096e3e92a23fb71987de56a5b487eca778a8951949c",
    "Unfolded the covolume, index, and height predicates. Checked the full basis for the " ++
    "covolume, the original family for the logarithmic index, and the same clearing scalar at the " ++
    "two conjugate places. Verified the forward ratio and its height bound, including the " ++
    "zero-volume convention."),
  (`colength_of_det,
    "vbp-binding-sha256-v3:2de189750bf0fb4365e44720d69d5a2f862cdfbf474c1c3a5ed2addcc0dc5d05",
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
