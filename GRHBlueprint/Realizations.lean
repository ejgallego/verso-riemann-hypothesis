import VersoBlueprint.Realizations.Authoring

namespace GRHBlueprint.Realizations

open Lean Elab Command Informal.Realizations

/-- Nodes with a Reader correspondence, authored in their chapter blocks. -/
private def authoredReaders : Array Name := #[
  `public_half_plane, `public_dirichlet_zeros, `public_primitive_zeros, `public_rh,
  `public_zeta_zeros, `main_inequality, `short_span, `upper_chain_datum, `one_sided_bound,
  `one_sided_criterion, `short_index, `seesaw_identity, `enough_forms, `good_poincare_spread]

private def fileReaders : Array Name := #[
  `long_forms, `chain_determinant_factorization, `exchange_identity, `one_lift_height,
  `eventually_exists_data, `total_remainder_eq, `covolume_add_index_nonneg,
  `integral_prime_remainder, `polar_prime_remainder, `prime_remainder_window,
  `height_volume_div, `colength_of_det]

/-- All Reader correspondences, in registration order. -/
def readerLabels : Array Name := authoredReaders ++ fileReaders

private def project : Name := `GRHBlueprint

private def readerDocument (label : Name) : DocumentKey :=
  ⟨.prose project, s!"GRHBlueprint/Reader/{label}.txt"⟩

private def statement (label origin format : Name) : RealizationKey :=
  ⟨label, origin, format, `statement⟩

private def readerLink (label : Name) : TranslationKey :=
  ⟨project, label.str "readerCorrespondence"⟩

private def readerClaim (label : Name) : ClaimKey :=
  ⟨readerLink label, `statement⟩

/-- The review of the Reader statement against its compiled Lean declaration for this label. -/
def readerReviewRequirement (label : Name) : RequirementKey :=
  ⟨.claim (readerClaim label), `checkCorrespondence⟩

private def nativeRealization (label : Name) : RealizationKey :=
  let role := if label == `upper_chain_datum then `implementation else `statement
  ⟨label, project, `lean, role⟩

private def claimInterpretation (label : Name) : String :=
  let claim :=
    if label == `upper_chain_datum then
      "The reader text faithfully describes the Lean definition of a chain datum, " ++
        "including its fields and their conditions."
    else "The reader statement faithfully restates the Lean statement (signature, with named propositions unfolded)."
  claim ++ " The adopted Markdown docstring is included as context."

/-- Literal bindings approved by Astra against the compiled declarations and the selected Reader sources. -/
private def reviewedReaders : Array (Name × Informal.Validation.ContentBinding × String) := #[
  (`public_half_plane,
    "vbp-binding-sha256-v6:5f2845080088c4cc18f1006b753cd75aba89e18b64c4ce269e061c082c2f4fc4",
    "Unfolded the Lean proposition. The Verso statement covers every positive modulus, character " ++
    "and complex argument in the strict half-plane. It excludes exactly the principal character at one."),
  (`public_dirichlet_zeros,
    "vbp-binding-sha256-v6:222fdaabcc0a2a8f423bca3ce55221e6335c5226f9d396e91feed9736c4ef3cd",
    "Unfolded the named proposition and checked all positive moduli, all Dirichlet characters, both " ++
    "strict strip bounds, and the critical-line conclusion."),
  (`public_primitive_zeros,
    "vbp-binding-sha256-v6:4c56942fa8764d65f9a49d34fadf8621777ae3559182682ab976e741865990d6",
    "Unfolded the named proposition and checked that primitivity restricts the characters while both " ++
    "strip bounds remain strict."),
  (`public_rh,
    "vbp-binding-sha256-v6:132f5ae140fe61820e1d9177e244bf6a4b91a1d262d4f7a4c1279f80014c9d36",
    "Unfolded Mathlib's Riemann hypothesis and checked its exclusions of one and −2(n + 1) and the " ++
    "critical-line conclusion for all remaining zeros."),
  (`public_zeta_zeros,
    "vbp-binding-sha256-v6:911749a4f91d05eb46fbe5f9b53c64d2227597866c680307d427b061096774fd",
    "Unfolded the explicit zeta-zero proposition and checked its exclusions of one and −2(n + 1) and " ++
    "its real-part conclusion."),
  (`main_inequality,
    "vbp-binding-sha256-v6:90e84b92e27d4686ae04f18bb5f5d118877a8f55730fcb79f9ec39687e145ba6",
    "Checked the admissible parameters and four scale inequalities, the signed prime-sum remainder, " ++
    "and the fifth power of the logarithm in the bound."),
  (`short_span,
    "vbp-binding-sha256-v6:3c16eebc2caa7f6862ef11e43db44bca4e43a3b386db679b6f02d3b26e43f7bb",
    "Checked the complex span, integrality at every prime and place, all elements of the chosen group, " ++
    "and the squared lift-coordinate norm after each field automorphism with its fourth-power error."),
  (`upper_chain_datum,
    "vbp-binding-sha256-v6:bbd581ba786e9759a3b793ca8fa2a04dfd0a477d2794ebaf243902fde6600963",
    "Checked the structure and its inherited conditions for the principal level M = p₀p₁. " ++
    "Verified vanishing away from Mq, cleared integrality away from q, " ++
    "denominator one, the empty-Q bound for every field automorphism, and joint twisted invariance."),
  (`one_sided_bound,
    "vbp-binding-sha256-v6:902ab6fd221407d34d2b94c1057658220f2036681ff244e8698ed8db428d83fc",
    "Checked the congruence for the prime d, the centering at c_q(d), and the coefficient " ++
    "128φ(q₀) + 32 and exponent −1/2 + ε on the real tail."),
  (`one_sided_criterion,
    "vbp-binding-sha256-v6:2b19097775269bf76e36d25f0bc488a02ad63111503386a04129ababc6ccb4eb",
    "Checked that both A and the real-tail threshold may depend on the prime d. The conclusion " ++
    "covers every character modulo q₀ and excludes ρ = 1 throughout the strict half-plane Re ρ > " ++
    "β."),
  (`short_index,
    "vbp-binding-sha256-v6:ba68b3f13c90b3251d160a9f5d836d3d8076c1d7664586958e44b3c028309f64",
    "Checked the integral ramified source at every prime and place, the freedom to choose a " ++
    "translate for each family member, and the exact logarithmic index budget with a common " ++
    "carrying matrix for all twists allowed at each place."),
  (`seesaw_identity,
    "vbp-binding-sha256-v6:2964176798972a9a47efd9b719bf4d2a8e1e0c642dee1291e5ab492b26a8ff41",
    "Checked the Poincaré choices, allowable twists, one scalar shared across twists, and the " ++
    "twist-dependent chain datum and equality for every ramified source form."),
  (`enough_forms,
    "vbp-binding-sha256-v6:9feadd8d461140d257b1650c967f754bd2bdfe38362620e60ff3ae61dfe29b3b",
    "Checked positivity of the target dimension, the factor 5 d_T log(1 + 2b²) in the budget, and " ++
    "the (1 − 4/b²)d_T bound for the span of normalized images of the ramified source."),
  (`good_poincare_spread,
    "vbp-binding-sha256-v6:a876187a916857b5a4b0d8df7d37f438a6e0586e0a75698023cacd551e606afa",
    "Unfolded the spreading condition and checked the full source, translation before the scaled " ++
    "good projection, and the exact preimage bound with error 3/(16b²)."),
  (`long_forms,
    "vbp-binding-sha256-v6:fc929a5d938e82bee47fcd4504a635567daad071c49dedd10c7fbd570c2e1b54",
    "Checked the near-full dimension and independence hypotheses, the conjugate Gram " ++
    "determinants, and a single carrying matrix at each place for every allowed twist. " ++
    "Substitution of M and S gives d_T(M − 3S) ≤ c + 2δ."),
  (`chain_determinant_factorization,
    "vbp-binding-sha256-v6:462d059d93a456a21711cb262473c0055582011e2894dad8287d2f59a2cc4838",
    "Unfolded both Gram determinants and the quotient ratios. Checked positivity at the actual " ++
    "twist ξʲ, the common integer exponent with real half-power, the pairwise factors inside the " ++
    "target-dimension power, and the single-lift ratios outside it."),
  (`exchange_identity,
    "vbp-binding-sha256-v6:5df0e37621c95c64130c04a7011012782fef13ad0264b6c1aa797585ee6d74e9",
    "Checked the signed ranks and weights, the Schwartz vectors chosen before the modulus, and " ++
    "the nonzero scalar shared by all matched residue functions for that modulus and character. " ++
    "Its squared magnitude uses the distinct residue-field sizes and the partial Hecke factors."),
  (`one_lift_height,
    "vbp-binding-sha256-v6:4a1252883c75601adeb06224f9cf9020d071d9059eca784ef7799cce725c4e73",
    "Checked 1 ≤ z ≤ 5r, z ≤ c(τ) ≤ 4b, exact ramification at the chosen places, and both " ++
    "regularity estimates for denominators. Unfolding the single lift gives the height bound for " ++
    "Zⱼ(1)/Zⱼ(ξ_ι^j)."),
  (`eventually_exists_data,
    "vbp-binding-sha256-v6:a4743e845687569c6e00cf1fef577858f154c1548bfd630e46aee81427d43ec5",
    "Checked the floor at the second cut-off, all three least choices, the five scale " ++
    "inequalities, and the tower relation 2^s = m^22 against the data fields."),
  (`total_remainder_eq,
    "vbp-binding-sha256-v6:e6a679429bbb3acb0d5f7cd0f8e79bbbf784237d377d35e2f648a421fb084cc0",
    "Checked the local cut-offs and weights, the translating class, and the signs and " ++
    "multiplicities of the centered remainders for the same prime d."),
  (`covolume_add_index_nonneg,
    "vbp-binding-sha256-v6:9120e1d666acf428c1429708953d2f062592d63b92c068a4b0aab98d3e53ca9c",
    "Checked the joint basis, the untwisted injection, and the same clearing scalar at conjugate " ++
    "places. The reciprocal squared norms and volume ratios have separate height bounds, and the " ++
    "two completion costs are multiplied by n′."),
  (`integral_prime_remainder,
    "vbp-binding-sha256-v6:3ef76559d46ea1068aa073cee38736b64c2fe852bbc29612b6c3c733cdf9c1dd",
    "Checked the odd prime and coprimality hypotheses, the strict half-plane Re s > 1, and the " ++
    "Laplace kernel with its shift. Unfolded the signed remainder and logarithmic-derivative mean " ++
    "to verify the divisions by s and s − 1 and the placement of the centering term."),
  (`polar_prime_remainder,
    "vbp-binding-sha256-v6:01299f766085e572a47542af1392f42fe25a9f83268e9730f47fc0d2c59b6505",
    "Checked the odd prime and coprimality hypotheses. Unfolded the polar-function predicate " ++
    "to check absolute convergence to the right of two, " ++
    "meromorphic continuation to the right of zero, and at most simple poles. Checked removal at " ++
    "one and the signed difference of zero orders with denominator φ(q)ρ(1 − ρ)."),
  (`prime_remainder_window,
    "vbp-binding-sha256-v6:5f9def5a259c0fa797a7824db7f8213a5d41e0f48ae09263488b90532e609346",
    "Checked the real cut-off 0 < y ≤ A, the positive-part kernel and normalization by A, and the " ++
    "exact main terms. Unfolded the centering constant for any prime d and positive modulus q."),
  (`height_volume_div,
    "vbp-binding-sha256-v6:d625f881543867f12e079e5134d7b3227d33bfdc009100410e4d45e7889b0cb0",
    "Unfolded the covolume, index, and height predicates. Checked the full basis for the " ++
    "covolume, the original family for the logarithmic index, and the same clearing scalar at the " ++
    "two conjugate places. Verified the forward ratio and its height bound, including the " ++
    "zero-volume convention."),
  (`colength_of_det,
    "vbp-binding-sha256-v6:f35167e9efcb2b33fb698238765bae9d36a6a5efee2952995e6a19750534d15f",
    "Unfolded total divisibility and colength divisibility. Checked that det A divides z, that " ++
    "the image of A lies in L, and that every finite family admits a carrying matrix of the " ++
    "family's size whose determinant divides z.")]

private def readerReviewId (label : Name) : Name :=
  label.str "astraReaderReview"

run_cmd liftCoreM do
  Authoring.configureProject project
  Authoring.stage `readerStatements {
    sources := fileReaders.map fun label => { key := readerDocument label, format := `reader }
    realizations := fileReaders.map fun label =>
      let doc := readerDocument label
      { key := statement label project `reader, context := doc.context,
        body := .materialized #[] #[doc] }
    translations := readerLabels.map fun label =>
      let format := if authoredReaders.contains label then `verso else `reader
      { key := readerLink label, kind := .correspondence,
        source := #[{ realization := statement label project format }],
        target := #[{ realization := nativeRealization label },
          { realization := statement label project `docstring, role := .context }] }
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
