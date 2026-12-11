import GRHBlueprint.Diagrams.Plot
import GRHBlueprint.Diagrams.MathBox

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

open MathBox Box in
/-- `stop at 2/b² = 1/32`, with both fractions stacked. The label sits between two grid lines,
so its fractions use a tighter gap than the default. The label cannot grow between the two
traces, so its exponent uses a larger script scale to stay at least 12 px on a 390 px screen. -/
private def stopLabel : Box :=
  let st : Style := { fracGap := 0.10, scriptScale := 0.9 }
  let T := text st
  hbox [T "stop at", space (FigureFont.width 1 true " "), frac st (T "2") (sup st (T "b") (T "2")),
    space st.thick, T "=", space st.thick, frac st (T "1") (T "32")]

def greedyTranslates : Scene where
  id := "greedy-translates"
  height := 628
  title := "How many translates suffice?"
  desc := "Until the stopping threshold is met, one can choose translates so that the full-source " ++
    "missing fraction contracts by a factor at most 3/5 when the source and target dimensions " ++
    "agree, or 4/5 when the source dimension is half the target dimension. Starting at one, " ++
    "the two envelopes first cross the stopping threshold 2/b², which is 1/32 for b = 8, at 7 and 16 steps. " ++
    "With γ = 2D_X/(5d_T), the proof budget ⌈log 32 / γ⌉ gives 9 and 18 steps, respectively."
  caption := "For b = 8 the full-source stopping allowance is 1/32. The proof budget is " ++
    "⌈log 32 / γ⌉ with γ = 2D_X/(5d_T). The actual span can reach the stopping threshold sooner. " ++
    "Restricting to the ramified source loses at most another 1/32, so the total missing fraction " ++
    "is at most 1/16. Actual parameters are astronomically larger; only the shape is meaningful."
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
      -- Between the two traces, with its ink centred between the 1/16 grid line and the rule.
      stopLabel.drawInkCentred {} 360 ((p.y ((1 / 16 : Float).log2) + rule) / 2) 24 amber,
      greedyTrace (3/5) blue true, greedyTrace (4/5) teal false,
      line (p.x 7) (p.y (7 * (3/5 : Float).log2) + 9) 246 453 blue,
      formula 205 475 28 ["D", subscript "X", " = d", subscript "T", ": 7 steps"] blue,
      line (p.x 16) (p.y (16 * (4/5 : Float).log2) + 7) 521 453 teal,
      formula 470 475 28 ["D", subscript "X", " = d", subscript "T", "/2: 16 steps"] teal,
      budget 9 blue, budget 18 teal,
      text 74 568 "Proof budget" 26 muted,
      text (p.x 9) 568 "9" 24 blue 700 "middle", text (p.x 18) 568 "18" 24 teal 700 "middle",
      text 320 596 "Greedy steps k" 24 ink 600 "middle"]

/-- Variable exponents occupy ranges on the axis. No numerical slack or β is selected. -/
def remainderExponents : Scene where
  id := "remainder-exponents"
  height := 734
  title := "Why −1/2 is the threshold"
  desc := "The integer cut-off corrections have exponents −2 and −2 + ε. For fixed 0 < ε < 1/100 " ++
    "and all sufficiently large integers x, adding both corrections to the algebraic term gives " ++
    "the upper bound (64φ(q₀) + 3)x^(−1/2 + 6ε). For each ε > 0 the real bound holds for all " ++
    "sufficiently large real x with exponent −1/2 + ε, strictly greater than −1/2. The amber ray " ++
    "shows these exponents up to zero. Choosing ε = β − 1/2 gives exactly β − 1. For every " ++
    "character the criterion applies at ρ ≠ 1 with 1/2 < β < Re ρ. It needs the eventual " ++
    "remainder bound for every prime in the specified class. The threshold may depend on the prime."
  caption := "For fixed 0 < ε < 1/100 and all sufficiently large integers x, the algebraic term " ++
    "and the two cut-off corrections give the one-sided upper bound (64φ(q₀) + 3)x^(−1/2 + 6ε). " ++
    "For each requested ε > 0 the exponent −1/2 + ε holds for all sufficiently large real x. " ++
    "The proof uses δ = min(1/200, ε/6), so 6δ ≤ ε. For ρ ≠ 1 and 1/2 < β < Re ρ, the " ++
    "choice ε = β − 1/2 supplies the exponent β − 1 required by the zero-free criterion."
  body := Id.run do
    let p : Frame := ⟨-2, 0, 0, 1, 53, 0, 530, 1⟩
    let cut := p.x (-2)
    let half := p.x (-0.5)
    let cutEnd := p.x (-2 + 1/100)
    let algebraicEnd := p.x (-0.5 + 6/100)
    return #[
      text 320 37 "Why −1/2 is the threshold" 35 ink 700 "middle",
      text 320 81 "Exponents of the remainder bounds" 26 muted 400 "middle",
      text 43 139 "Cut-off corrections" 26 teal 700,
      formula 154 178 28 ["x", superscript "−2", " + 2x", superscript "−2 + ε"] teal,
      text 592 139 "Algebraic term" 26 blue 700 "end",
      formula 493 178 28 ["64φ(q", subscript "0", ")x", superscript "−1/2 + 6ε"] blue,
      line 150 197 cutEnd 234 teal, line cutEnd 234 cutEnd 249 teal,
      line 492 197 algebraicEnd 234 blue, line algebraicEnd 234 algebraicEnd 249 blue,
      p.numberLine 258 #[(-2,"−2"), (-1.5,"−3/2"), (-1,"−1"), (-0.5,"−1/2"), (0,"0")],
      line cut 251 cutEnd 251 teal 5, circle cut 251 4 teal,
      line half 251 algebraicEnd 251 blue 5,
      arrow half 316 (p.x 0) 316 amber 4, circle half 316 6 white amber,
      text (half - 18) 316 "Real exponents  −1/2 + ε" 24 amber 700 "end",
      text 320 368 "From integer x to real x" 27 ink 700 "middle",
      formula 320 411 30 ["−1/2 + 6δ  ≤  −1/2 + ε"] blue,
      text 320 453 "Choose δ = min(1/200, ε/6) for the integer bound." 23 muted 400 "middle",
      rect 23 491 594 220 amberTint,
      text 320 525 "Threshold for the zero-free criterion" 26 amber 700 "middle",
      formula 320 573 30 ["−1/2 + ε = β − 1", "   (ε = β − 1/2)"],
      formula 320 627 30 ["β − 1 > −1/2  if and only if  β > 1/2"] amber,
      text 320 677 "Critical line   Re s = 1/2" 26 ink 600 "middle"]

end GRHBlueprint.Diagrams
