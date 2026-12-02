import GRHBlueprint.Diagrams.Drawing

namespace GRHBlueprint.Diagrams

open Drawing

/-- Reciprocal heights at the same local twists give Theorem C for the chosen family. -/
def longForms : Scene where
  id := "long-forms"
  height := 1118
  title := "Why a nearly full family is long"
  desc :=
    "Complete the n independent forms to a basis with n′ auxiliary forms, one per missing " ++
    "dimension. The lifted Gram determinant is the squared volume Z of the whole lift times a " ++
    "basis determinant that cancels between twists. Choose the local twists supplied by the " ++
    "inverse-height estimate. At each pair ι, use the same twist for both ratios. The family of " ++
    "twisted to untwisted squared-volume ratios has height at most c + 2δ + n′(2x₁²b² + b). The " ++
    "reciprocal family has height at most the target dimension times (b + S − M), where M is the " ++
    "main amount and S = f a (log b)⁴. Their pointwise product is one, so the two signed upper " ++
    "bounds sum to at least zero. Near-full rank gives at most 4/b² times the target dimension in " ++
    "missing directions. Since 4(2x₁² + 1/b) ≤ b, completion costs at most b times the target " ++
    "dimension. Using b ≤ S for both error terms gives c + 2δ at least the target dimension times " ++
    "(M − 3S)."
  caption :=
    "Fix admissible data. Suppose the independent forms span at least a fraction 1 − 4/b² of the " ++
    "target dimension. Here M is the main amount and S = f a (log b)⁴. The certificates c (V in " ++
    "the overview) and δ bound the logarithm of the squared covolume and the logarithmic index of " ++
    "this same family. The Gram pairing uses ι and its conjugate, hence two index costs. For each " ++
    "height bound, one nonzero multiplier controls the finite-place denominators across all ι. The " ++
    "budget adds a logarithmic bound on the multiplier’s archimedean conjugates to the denominator " ++
    "losses over any finite set of primes."
  body := #[
    text 320 35 "Why a nearly full family is long" 32 ink 700 "middle",
    rect 24 72 592 180 blueTint,
    text 44 101 "Complete the basis" 27 blue 700,
    formula 320 151 30 ["n forms  +  n′ auxiliary forms"],
    formula 320 202 31 ["n′ = d", subscript "T", " − n"] blue,
    text 320 278 "The basis factor cancels between twists." 25 muted 400 "middle",
    formula 320 330 31 ["Z(ξ) = det(Θ", subscript "ξ", superscript "∗", "Θ", subscript "ξ", ")"],
    line 24 361 616 361 outline 1,
    text 44 396 "Use the same local twist in both ratios" 27 ink 700,
    rect 24 430 592 112 tealTint teal,
    formula 320 459 29 ["Z(ξ", subscript "ι", ") / Z(1)"] teal,
    formula 320 509 29 ["Height ≤ c + 2δ + n′(2x₁²b² + b)"],
    rect 24 557 592 112 blueTint blue,
    formula 320 587 29 ["Z(1) / Z(ξ", subscript "ι", ")"] blue,
    formula 320 637 29 ["Height ≤ d", subscript "T", "(b + S − M)"],
    text 320 707 "Pointwise product = 1" 28 ink 700 "middle",
    text 320 747 "The two signed height bounds sum to at least zero." 23 muted 400 "middle",
    formula 320 797 29 ["d", subscript "T", "(M − S − b) ≤ c + 2δ + n′(2x₁²b² + b)"],
    line 24 838 616 838 outline 1,
    text 44 871 "Absorb the two error terms" 27 amber 700,
    formula 320 915 29 ["n′ ≤ 4d", subscript "T", "/b²     4(2x₁² + 1/b) ≤ b ≤ S"],
    formula 320 959 28 ["n′(2x₁²b² + b) ≤ 4d", subscript "T", "(2x₁² + 1/b) ≤ d", subscript "T", " b"],
    rect 24 997 592 103 amberTint amber,
    formula 320 1026 34 ["d", subscript "T", "(M − 3S) ≤ c + 2δ"] amber,
    text 320 1080 "Theorem C · joint bound for the family" 24 ink 600 "middle"]

end GRHBlueprint.Diagrams
