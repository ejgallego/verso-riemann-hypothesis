import VersoBlueprint.Realizations.Authoring

namespace GRHBlueprint.Realizations

open Lean Elab Command Informal.Realizations

/-- Nodes with a Reader correspondence, including the authored half-plane statement. -/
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
    "vbp-binding-sha256-v6:60bbc5c2ab95506461e3f882715194be5cd9132604085335ca0ed930be50e64c",
    "Unfolded the named proposition and checked all positive moduli, all Dirichlet characters, both " ++
    "strict strip bounds, and the critical-line conclusion."),
  (`public_primitive_zeros,
    "vbp-binding-sha256-v6:6941eb282908e8a971a3df9c5ec47df647ebeb272aa025b2c8b89d2e75a84e5e",
    "Unfolded the named proposition and checked that primitivity restricts the characters while both " ++
    "strip bounds remain strict."),
  (`public_rh,
    "vbp-binding-sha256-v6:bd6d88b01b904769a293d522ee8f2fae059c2a2545ca2c6f8d97a27c8121cb29",
    "Unfolded Mathlib's Riemann hypothesis and checked its exclusions of one and −2(n + 1) and the " ++
    "critical-line conclusion for all remaining zeros."),
  (`public_zeta_zeros,
    "vbp-binding-sha256-v6:de882c4aa6892d937e24e9c4631cdf028059f650ccdfff83ce3ee1431367d737",
    "Unfolded the explicit zeta-zero proposition and checked its exclusions of one and −2(n + 1) and " ++
    "its real-part conclusion."),
  (`main_inequality,
    "vbp-binding-sha256-v6:114b2015796d7304dbec562b18d1285dac7b6e00b28dc9f40ed3596299afd3b1",
    "Checked the admissible parameters and four scale inequalities, the signed prime-sum remainder, " ++
    "and the fifth power of the logarithm in the bound."),
  (`short_span,
    "vbp-binding-sha256-v6:2b32da418598c552528434482cd31ba08166bbe0db5c86b73d803fbf9ae8fef9",
    "Checked the complex span, integrality at every prime and place, all elements of the chosen group, " ++
    "and the squared lift-coordinate norm after each field automorphism with its fourth-power error."),
  (`upper_chain_datum,
    "vbp-binding-sha256-v6:123e6a4b2aca4720d07c8e9cd0c9795b02771d108b595d70d15848ea520c3859",
    "Checked the principal level p₀p₁, vanishing away from Mq, cleared integrality away from q, " ++
    "denominator one, the empty-Q bound for every field automorphism, and joint twisted invariance."),
  (`one_sided_bound,
    "vbp-binding-sha256-v6:8348483e365174edcddaf0a9489f9d440d990098ccfd060c56119d7189e5e9be",
    "Checked the congruence for the prime d, the centering at c_q(d), and the coefficient " ++
    "128φ(q₀) + 32 and exponent −1/2 + ε on the real tail."),
  (`one_sided_criterion,
    "vbp-binding-sha256-v6:92b949eedf4fa6fcd22e00f69c20e091ee976cd1a1b8c03fc0e31705652a8ada",
    "Checked that both A and the real-tail threshold may depend on the prime d. The conclusion " ++
    "covers every character modulo q₀ and excludes ρ = 1 throughout the strict half-plane Re ρ > " ++
    "β."),
  (`short_index,
    "vbp-binding-sha256-v6:cb6f009de28ed56a0337298af853992109e8d8c23de9bcfff79e230164729288",
    "Checked the integral ramified source at every prime and place, the freedom to choose a " ++
    "translate for each family member, and the exact logarithmic index budget with a common " ++
    "carrying matrix for all twists allowed at each place."),
  (`seesaw_identity,
    "vbp-binding-sha256-v6:ad04b48ef404904bcf121c763b3ac92a9ab9f89d62d17d6b5327f91f07191543",
    "Checked the Poincaré choices, allowable twists, one scalar shared across twists, and the " ++
    "twist-dependent chain datum and equality for every ramified source form."),
  (`enough_forms,
    "vbp-binding-sha256-v6:58f512104d0c21f276e05faae1df2332757e03da38568fcd23e3dcf991181d70",
    "Checked positivity of the target dimension, the factor 5 d_T log(1 + 2b²) in the budget, and " ++
    "the (1 − 4/b²)d_T bound for the span of normalized images of the ramified source."),
  (`good_poincare_spread,
    "vbp-binding-sha256-v6:0d56f38cdd053be0a7df4a9cf16f5b32d5fe3b152ecd8ef618b5a0ab306394d5",
    "Unfolded the spreading condition and checked the full source, the translate of the scaled " ++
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
  let fileReaders := readerLabels.filter (· != `public_half_plane)
  Authoring.stage `readerStatements {
    sources := fileReaders.map fun label => { key := readerDocument label, format := `reader }
    realizations := fileReaders.map fun label =>
      let doc := readerDocument label
      { key := statement label project `reader, context := doc.context,
        body := .materialized #[] #[doc] }
    translations := readerLabels.map fun label =>
      let format := if label == `public_half_plane then `verso else `reader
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
