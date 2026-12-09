import GRHBlueprint.Diagrams.Plot
import GRHBlueprint.Diagrams.MathBox

namespace GRHBlueprint.Diagrams

open Drawing

private def hypotheticalMark (x y : Float) : Picture :=
  let diamond := Illuminate.PathData.empty
    |>.moveTo ⟨0, 9⟩ |>.lineTo ⟨9, 0⟩ |>.lineTo ⟨0, -9⟩ |>.lineTo ⟨-9, 0⟩ |>.close
  (Illuminate.Diagram.fromPath diamond ink { color := white, width := 2 }).translate x (-y)

open MathBox Box in
/-- `Φ_q(1) = (G_q(s)/s)′|_{s=1}`, with the quotient stacked inside stretched parentheses. -/
private def phiAtOne : Box :=
  let st : Style := {}
  let T := text st
  let quotient := delim st "(" ")" (frac st (hbox [sub st (T "G") (T "q"), T "(s)"]) (T "s"))
  let prime := T "′"
  hbox [sub st (T "Φ") (T "q"), T "(1)", space st.thick, T "=", space st.thick,
    evalBar st (hbox [quotient, raise (quotient.ascent - prime.ascent) prime]) (T "s=1")]

/-- Distinguish the integral's convergence domain from the continuation and its possible poles. -/
def primeRemainders : Scene where
  id := "prime-remainders"
  height := 1261
  title := "Which poles survive smoothing?"
  desc :=
    "Two rays compare real parts. For s with real part greater than one, the Dirichlet series and " ++
    "Laplace integral converge absolutely. The series equals s divided by the product of φ of q " ++
    "and the quantity s minus one, plus G sub q of s. The integral is called Φ sub q of s. It " ++
    "integrates R sub q of e to the v times exp((1−s)v) over nonnegative v. To evaluate it, divide " ++
    "G sub q of s by s, subtract c sub q, and divide the result by s minus one. The logarithmic " ++
    "main term cancels the double-pole term from smoothing. The amber dot at one marks a removable " ++
    "singularity. There G sub q equals c sub q, and the analytic value of Φ sub q is the " ++
    "derivative at one of the function s mapped to G sub q of s divided by s. The continuation " ++
    "reaches the right half-plane. At a point ρ with real part greater than zero, other than 1, " ++
    "the residue of G sub q is W sub ρ minus U sub ρ, divided by φ of q. The residue of Φ sub q is " ++
    "U sub ρ minus W sub ρ, divided by φ of q times ρ times the quantity one minus ρ. The dark " ++
    "diamond between one half and one is hypothetical. A simple pole there requires unequal total " ++
    "orders U and W for the untwisted and twisted factors, respectively."
  caption :=
    "Take q ≥ 1 and an odd prime d coprime to q. For the continuation theorem, also assume d ≡ 7 " ++
    "mod 8. The open endpoints mark the domains of the two displayed results. The diamond locates " ++
    "the real part of a hypothetical pole. Smoothing cancels the double-pole term against the " ++
    "logarithmic main term. U and W count zero orders across the untwisted and quadratically " ++
    "twisted entire Dirichlet factors, respectively. Equal totals cancel the residue even when " ++
    "both are positive."
  body := #[
    text 320 35 "Which poles survive smoothing?" 33 ink 700 "middle",
    text 42 94 "Integral converges" 25 teal 700,
    arrow 412 94 600 94 teal 4, circle 412 94 7 white teal,
    text 42 146 "Continuation" 25 blue 700,
    arrow 245 146 600 146 blue 4, circle 245 146 7 white blue,
    hypotheticalMark 370 146, circle 412 146 8 amber white,
    line 245 175 600 175 muted,
    line 245 169 245 183 muted, line 328.5 169 328.5 183 muted, line 412 169 412 183 muted,
    text 245 204 "0" 25 muted 400 "middle", text 328.5 204 "½" 25 muted 400 "middle",
    text 412 204 "1" 25 muted 400 "middle", text 599 204 "Real part" 24 muted 400 "end",
    rect 24 245 592 366 tealTint,
    text 44 278 "Absolute convergence" 28 teal 700,
    text 590 278 "Re s > 1" 27 teal 700 "end",
    text 44 334 "Dirichlet series" 25 ink 600,
    formula 320 384 29 ["∑", subscript "n≥1", " λ(n)n", superscript "−s",
      " = s/[φ(q)(s − 1)] + G", subscript "q", "(s)"],
    line 44 422 596 422 white 3,
    text 44 459 "Laplace integral" 25 ink 600,
    formula 320 510 29 ["Φ", subscript "q", "(s) = ∫₀", superscript "∞", " R", subscript "q",
      "(eᵛ)e", superscript "(1−s)v", " dv"],
    formula 320 565 29 ["= [G", subscript "q", "(s)/s − c", subscript "q", "]/(s − 1)"],
    rect 24 633 592 211 amberTint,
    circle 54 665 8 amber white,
    text 77 665 "Removable singularity at one" 27 amber 700,
    formula 320 708 29 ["G", subscript "q", "(1) = c", subscript "q"],
    phiAtOne.draw {} 320 786 29,
    rect 24 868 592 369 blueTint,
    text 44 900 "Meromorphic continuation" 27 blue 700,
    text 44 947 "Residues for Re ρ > 0,  ρ ≠ 1" 25 ink 400,
    formula 320 1000 29 ["Res", subscript "ρ", " G", subscript "q", " = (W", subscript "ρ",
      " − U", subscript "ρ", ")/φ(q)"],
    formula 320 1056 29 ["Res", subscript "ρ", " Φ", subscript "q", " = (U", subscript "ρ",
      " − W", subscript "ρ", ")/[φ(q)ρ(1 − ρ)]"],
    line 44 1095 596 1095 white 3,
    hypotheticalMark 58 1140,
    text 82 1140 "Hypothetical point with ½ < Re ρ < 1" 25 ink 600,
    formula 320 1197 29 ["Possible simple pole only if U", subscript "ρ", " ≠ W", subscript "ρ"]]

private def kernel (z t : Float) : Float := max (1 / t - 1 / z) 0

private def cutoffChart (x x₁ : Float) (shortLabel longLabel : String) (exploring : Bool) : Picture := Id.run do
  let upper : Plot.Frame := {
    xMin := 0.8, xMax := 6.2, yMin := if exploring then -0.09 else -0.07, yMax := if exploring then 0.9 else 0.81,
    left := 94, top := 272, width := 486, height := 233 }
  let lower := { upper with top := 670, height := 134, yMin := if exploring then -0.57 else -0.29, yMax := 0.04 }
  let inputs := #[1, 2, 3, 4, 5, 6]
  let ticks := inputs.map fun n => (n.toFloat, toString n)
  let short : Plot.Series := {
    label := ["K", subscript shortLabel, s!" (z = x = {shortLabel})"], value := kernel x,
    color := teal, radius := 3.8, dash := .dashed }
  let long : Plot.Series := {
    label := ["K", subscript longLabel, s!" (z = x₁ = {longLabel})"], value := kernel x₁,
    color := blue, radius := 8, openMarker := true }
  let diff : Plot.Series := {
    label := ["K", subscript shortLabel, "(t) − K", subscript longLabel, "(t)"],
    value := fun t => short.value t - long.value t, color := amber, radius := 4.5 }
  let curves := upper.clip #[
    upper.curve long 1 6 160 #[x₁], upper.curve short 1 6 160 #[x],
    upper.samples long inputs, upper.samples short inputs]
  let difference := lower.clip #[
    lower.curve diff 1 6 160 #[x, x₁], lower.samples diff inputs]
  return group #[
    short.legend 79 202 189, long.legend 352 484 189,
    text 43 244 "Kernel weight" 26 ink 700,
    formula 320 632 30 ("Difference   " :: diff.label) diff.color,
    upper.axes ticks #[(0, "0"), (0.25, "¼"), (0.5, "½"), (0.75, "¾")],
    curves,
    lower.axes ticks (if exploring then #[(0, "0"), (-0.25, "−¼"), (-0.5, "−½")]
      else #[(0, "0"), (-0.125, "−⅛"), (-0.25, "−¼")]),
    difference]

/-- Two illustrative cut-offs, drawn from the actual positive-part kernel on a common t-axis. -/
def cutoffKernel : Scene where
  id := "cutoff-kernel"
  height := 1015
  title := "How the cut-off changes the kernel"
  desc :=
    "For t at least one, the kernel with cut-off z is the positive part of 1/t minus 1/z. Two " ++
    "curves show illustrative cut-offs x = 2 and x₁ = 4. Integer inputs are marked. The dashed " ++
    "curve with filled dots vanishes at two. The solid curve with open circles remains positive " ++
    "until four. At t = 1 their respective weights are one half and three quarters. At two they " ++
    "are zero and one quarter, and at three they are zero and one twelfth. Both are zero from four " ++
    "onward. The lower graph gives the weight at the smaller cut-off minus the weight at the " ++
    "larger one. It stays at minus one quarter up to two, rises as one quarter minus 1/t up to " ++
    "four, and stays at zero thereafter."
  caption :=
    "Each curve gives a kernel weight at a real input t. Multiply the integer samples by λ(n) and " ++
    "sum to obtain the smoothed sum. The lower graph is the weight of the error between the two " ++
    "cut-offs; it vanishes for t ≥ x₁. For each cut-off, the corresponding signed remainder also " ++
    "subtracts the logarithmic main term and the centering constant."
  body := #[
    text 320 35 "How the cut-off changes the kernel" 32 ink 700 "middle",
    formula 320 92 31 ["K", subscript "z", "(t) = max(1/t − 1/z, 0)"],
    text 320 140 "Illustrative cut-offs" 26 muted 600 "middle",
    cutoffChart 2 4 "2" "4" false,
    text 580 564 "Input t" 24 muted 400 "end",
    line 40 598 600 598 outline 1,
    text 580 864 "Input t" 24 muted 400 "end",
    rect 32 892 576 95 amberTint,
    text 320 922 "Constant to 2, then rising to zero" 25 amber 700 "middle",
    text 320 961 "Between the cut-offs, the difference is ¼ − 1/t." 24 ink 400 "middle"]

/-- The explorer uses half-integer cut-offs and a fixed scale across all states. -/
def cutoffExplorerSvg (shortHalf longHalf : Nat) : String := Id.run do
  if shortHalf < 3 || shortHalf ≥ longHalf || longHalf > 12 then return ""
  let label (n : Nat) := toString (n / 2) ++ (if n % 2 == 0 then "" else ".5")
  let short := label shortHalf
  let long := label longHalf
  let scene : Scene := {
    id := "cutoff-explorer", height := 891, title := "Illustrative cut-offs",
    desc := "", caption := "", body := #[
      text 320 42 "Illustrative cut-offs" 32 ink 700 "middle",
      formula 320 99 30 ["K", subscript "z", "(t) = max(1/t − 1/z, 0)"],
      cutoffChart (shortHalf.toFloat / 2) (longHalf.toFloat / 2) short long true,
      text 580 564 "Input t" 24 muted 400 "end",
      text 580 864 "Input t" 24 muted 400 "end"] }
  -- An SVG loaded through `<img>` cannot see the page's `@font-face` rules or fetch fonts, so the
  -- preset carries the subset of the figure face that its labels use as data URIs.
  return "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 640 891\">" ++
    s!"<title>Illustrative cut-offs {short} and {long}</title>" ++
    s!"<style>{FigureFont.presetFaceCss}</style>" ++ scene.svgBody ++ "</svg>"

end GRHBlueprint.Diagrams
