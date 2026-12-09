import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Illuminate Illuminate.Diagram Drawing Compose

namespace LongForms

/-- Column width inside the 640-unit canvas, and the margin above and below it. -/
private def column : Float := 592
private def margin : Float := 24

private def ratioRows (lhs : List FormulaSpan) (color : Color) (bound : List FormulaSpan) :
    List (Align × Picture) :=
  [(.center, mathLabel 29 lhs color), (.center, mathLabel 29 bound)]

private def ratioA := ratioRows ["Z(ξ", subscript "ι", ") / Z(1)"] teal ["Height ≤ c + 2δ + n′(2x₁²b² + b)"]
private def ratioB := ratioRows ["Z(1) / Z(ξ", subscript "ι", ")"] blue ["Height ≤ d", subscript "T", "(b + S − M)"]

/-- Both ratio panels take the wider one's measured width. -/
private def ratioWidth : Float := max (panelWidth ratioA 24) (panelWidth ratioB 24)

private def heading (s : String) (color : Color) : Picture :=
  row column (.left 20) (label s 27 color 700)

/-- The figure as one column, centred on the origin. Rows keep the hand-placed scene's text, sizes
and palette; their positions, the panel sizes and the canvas height follow from measured
envelopes. -/
def composed : Picture :=
  let col := vsep 0 [
    row column .center (label "Why a nearly full family is long" 32 ink 700),
    gap 22,
    row column .center <| panel blueTint (padX := 24) [
      (Align.left 0, label "Complete the basis" 27 blue 700),
      (Align.center, mathLabel 30 ["n forms  +  n′ auxiliary forms"]),
      (Align.center, mathLabel 31 ["n′ = d", subscript "T", " − n"] blue)],
    gap 18,
    row column .center (label "The basis factor cancels between twists." 25 muted),
    gap 16,
    row column .center (mathLabel 31 ["Z(ξ) = det(Θ", subscript "ξ", superscript "∗", "Θ",
      subscript "ξ", ")"]),
    gap 20, hrule column, gap 20,
    heading "Use the same local twist in both ratios" ink,
    gap 18,
    row column .center <| namedWithAnchors `ratioA <|
      panel tealTint ratioA (border := teal) (padX := 24) (w := some ratioWidth),
    gap 16,
    row column .center <| namedWithAnchors `ratioB <|
      panel blueTint ratioB (border := blue) (padX := 24) (w := some ratioWidth),
    gap 22,
    row column .center (namedWithAnchors `product (label "Pointwise product = 1" 28 ink 700)),
    gap 14,
    row column .center (label "The two signed height bounds sum to at least zero." 23 muted),
    gap 14,
    row column .center (mathLabel 29 ["d", subscript "T", "(M − S − b) ≤ c + 2δ + n′(2x₁²b² + b)"]),
    gap 20, hrule column, gap 20,
    heading "Absorb the two error terms" amber,
    gap 16,
    row column .center (mathLabel 29 ["n′ ≤ 4d", subscript "T", "/b²     4(2x₁² + 1/b) ≤ b ≤ S"]),
    gap 12,
    row column .center (mathLabel 28 ["n′(2x₁²b² + b) ≤ 4d", subscript "T", "(2x₁² + 1/b) ≤ d",
      subscript "T", " b"]),
    gap 20,
    row column .center <| panel amberTint (border := amber) (padX := 28) [
      (Align.center, mathLabel 34 ["d", subscript "T", "(M − 3S) ≤ c + 2δ"] amber),
      (Align.center, label "Theorem C · joint bound for the family" 24 ink 600)]]
  -- Join the two ratios on the right and lead them into their product, through named anchors.
  let elbow := ratioWidth / 2 + 22
  let joint (src : Lean.Name) (d : Picture) : Picture :=
    d.connectU { point := src, shift := ⟨2, 0⟩ }
      { point := `product.east, shift := ⟨10, 0⟩, arrowhead := some {} } elbow
      (stroke := stroke outline 2)
  joint `ratioB.east (joint `ratioA.east col)

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end LongForms

open LongForms

/-- Reciprocal heights at the same local twists give Theorem C for the chosen family. -/
def longForms : Scene where
  id := "long-forms"
  height := canvasHeight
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
  body := #[composed.translate 320 (-(margin + ext composed Vec2.north))]

end GRHBlueprint.Diagrams
