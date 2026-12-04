import GRHBlueprint.Diagrams.Plot

namespace GRHBlueprint.Diagrams

open Drawing Plot

private def greedyFrame : Frame :=
  ⟨-0.5, 18.5, -6.5, 0.25, 70, 154, 550, 346⟩

/-- Until stopping, the logarithm of the geometric envelope is linear in the step count. -/
private def greedyTrace (ratio : Float) (color : Illuminate.Color) (hollow : Bool) : Picture := Id.run do
  let p := greedyFrame
  let slope := ratio.log2
  let steps := (((1 / 32 : Float).log2 / slope).ceil).toUInt64.toNat
  let s : Series := {
    label := []
    value := fun k => k * slope
    color := color
    radius := if hollow then 7 else 4
    openMarker := hollow
    dash := if hollow then .solid else .dashed }
  return p.clip #[p.curve s 0 steps.toFloat steps, p.samples s (Array.range (steps + 1))]

def greedyTranslates : Scene where
  id := "greedy-translates"
  height := 628
  title := "How many translates suffice?"
  desc := "Starting at one, the full-source missing fraction contracts by a factor at most " ++
    "3/5 when the source and target dimensions agree, or 4/5 when the source dimension is half " ++
    "the target dimension. The blue and teal envelopes first cross the stopping rule at 7 and " ++
    "16 steps. The logarithmic proof budgets round up to 9 and 18 steps, respectively."
  caption := "For b = 8 the full-source stopping allowance is 1/32. Restricting to the ramified " ++
    "source loses at most another 1/32, so the total missing fraction is at most 1/16. The actual " ++
    "span can reach the stopping threshold sooner. Actual parameters are astronomically larger; only the shape is meaningful."
  body := Id.run do
    let p := greedyFrame
    let rule := p.y ((1 / 32 : Float).log2)
    let budget := fun k c => group #[line (p.x k) 500 (p.x k) 544 c 2,
      circle (p.x k) 546 3 c]
    return #[
      text 320 38 "How many translates suffice?" 35 ink 700 "middle",
      text 320 83 "Upper bound on the missing fraction of the full target" 24 muted 400 "middle",
      text 320 115 "Illustrative values: b = 8" 24 muted 400 "middle",
      p.log₂Axes #[(0,"0"), (4,"4"), (8,"8"), (12,"12"), (16,"16")]
        #[(1,"1"), (1/2,"1/2"), (1/4,"1/4"), (1/8,"1/8"), (1/16,"1/16"), (1/32,"1/32")],
      line (p.x 0) rule (p.x 18) rule amber 2.5 .dashed,
      text 390 (rule - 17) "stop at 2/b² = 1/32" 22 amber 600 "middle",
      greedyTrace (3/5) blue true, greedyTrace (4/5) teal false,
      line (p.x 7) (p.y (7 * (3/5 : Float).log2) + 9) 246 453 blue,
      formula 215 475 24 ["D", subscript "X", " = d", subscript "T", ": 7 steps"] blue,
      line (p.x 16) (p.y (16 * (4/5 : Float).log2) + 7) 521 453 teal,
      formula 477 475 24 ["D", subscript "X", " = d", subscript "T", "/2: 16 steps"] teal,
      budget 9 blue, budget 18 teal,
      text 74 568 "Proof budget ⌈log 32 / γ⌉" 23 muted,
      text (p.x 9) 568 "9" 24 blue 700 "middle", text (p.x 18) 568 "18" 24 teal 700 "middle",
      text 320 596 "Greedy steps k" 24 ink 600 "middle"]

/-- Variable exponents occupy ranges on the axis. No numerical slack or β is selected. -/
def remainderExponents : Scene where
  id := "remainder-exponents"
  height := 734
  title := "Why the exponent is −1/2"
  desc := "On the exponent axis from −2 to 0, the cut-off corrections are at −2 and " ++
    "−2 + ε, while the algebraic term at −1/2 + 6ε sets the integer bound. The colored " ++
    "segments show the ranges for 0 < ε < 1/100. For real arguments the bound is available " ++
    "at every exponent strictly greater than −1/2. Choosing ε = β − 1/2 gives exactly β − 1."
  caption := "For sufficiently large x, the algebraic term gives a one-sided upper bound for " ++
    "the remainder. For each requested ε > 0 the real-argument proof uses the integer estimate " ++
    "with δ = min(1/200, ε/6), so 6δ ≤ ε. For 1/2 < β < Re ρ, the choice ε = β − 1/2 supplies " ++
    "the exponent β − 1 required by the zero-free criterion (with the principal pole excluded)."
  body := Id.run do
    let p : Frame := ⟨-2, 0, 0, 1, 53, 0, 530, 1⟩
    let cut := p.x (-2)
    let half := p.x (-0.5)
    let cutEnd := p.x (-2 + 1/100)
    let algebraicEnd := p.x (-0.5 + 6/100)
    return #[
      text 320 37 "Why the exponent is −1/2" 35 ink 700 "middle",
      text 320 81 "Integer bounds for 0 < ε < 1/100" 26 muted 400 "middle",
      text 43 139 "Cut-off corrections" 26 teal 700,
      formula 154 178 25 ["x", superscript "−2", " + 2x", superscript "−2 + ε"] teal,
      text 592 139 "Algebraic term" 26 blue 700 "end",
      formula 493 178 25 ["64φ(q", subscript "0", ")x", superscript "−1/2 + 6ε"] blue,
      line 150 197 cutEnd 234 teal, line cutEnd 234 cutEnd 249 teal,
      line 492 197 algebraicEnd 234 blue, line algebraicEnd 234 algebraicEnd 249 blue,
      p.numberLine 258 #[(-2,"−2"), (-1.5,"−3/2"), (-1,"−1"), (-0.5,"−1/2"), (0,"0")],
      line cut 251 cutEnd 251 teal 5, circle cut 251 4 teal,
      line half 251 algebraicEnd 251 blue 5,
      arrow half 316 607 316 amber 4, circle half 316 6 white amber,
      formula 214 316 24 ["Real exponents   −1/2 + ε"] amber,
      text 320 368 "From integer x to real x" 27 ink 700 "middle",
      formula 320 411 30 ["−1/2 + 6δ  ≤  −1/2 + ε"] blue,
      text 320 453 "Choose δ = min(1/200, ε/6) for the integer bound." 23 muted 400 "middle",
      rect 23 491 594 220 amberTint,
      text 320 525 "Threshold for the zero-free criterion" 26 amber 700 "middle",
      formula 320 573 30 ["−1/2 + ε = β − 1", "   (ε = β − 1/2)"],
      formula 320 627 32 ["β − 1 > −1/2  ⇔  β > 1/2"] amber,
      text 320 677 "Critical line   Re s = 1/2" 26 ink 600 "middle"]

end GRHBlueprint.Diagrams
