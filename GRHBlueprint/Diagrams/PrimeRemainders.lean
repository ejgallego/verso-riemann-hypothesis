import GRHBlueprint.Diagrams.Plot

namespace GRHBlueprint.Diagrams

open Drawing

private def hypotheticalMark (x y : Float) : Picture :=
  let diamond := Illuminate.PathData.empty
    |>.moveTo ⟨0, 9⟩ |>.lineTo ⟨9, 0⟩ |>.lineTo ⟨0, -9⟩ |>.lineTo ⟨-9, 0⟩ |>.close
  (Illuminate.Diagram.fromPath diamond amber { color := white, width := 2 }).translate x (-y)

/-- Distinguish the integral's convergence domain from the continuation and its possible poles. -/
def primeRemainders : Scene where
  id := "prime-remainders"
  height := 1160
  title := "Which poles survive smoothing?"
  desc :=
    "Two rays compare real parts. Absolute convergence of the series and integral is proved to the " ++
    "right of one. Meromorphic continuation reaches to the right of zero. For real part of s " ++
    "greater than one the Dirichlet series of λ equals s divided by φ(q)(s−1), plus G sub q of s. " ++
    "To evaluate the integral of R sub q of e to the v times exp((1−s)v) over nonnegative v, " ++
    "divide G sub q of s by s, subtract c sub q, and divide the result by s minus one. The " ++
    "logarithmic main term cancels the double-pole term from smoothing. At one, G sub q equals " ++
    "c sub q. The singularity is removable. The analytic value there is the derivative at one " ++
    "of the function s mapped to G sub q of s divided by s. In the rest of the continuation " ++
    "half-plane, the residue of G sub q is (W sub ρ − U sub ρ)/φ(q), and that of the continued " ++
    "integral Φ sub q is (U sub ρ − W sub ρ)/(φ(q)ρ(1−ρ)). The marked real part between one half " ++
    "and one is hypothetical. A simple pole there requires unequal total orders U and W for the " ++
    "untwisted and twisted factors, respectively."
  caption :=
    "Take q ≥ 1 and an odd prime d coprime to q. For the continuation theorem also assume d ≡ 7 " ++
    "mod 8. The open circles exclude the two boundaries. The diamond locates the real part of a " ++
    "hypothetical pole. Smoothing cancels the double-pole term against the logarithmic main term. " ++
    "U and W count zero orders across the untwisted and quadratically twisted entire Dirichlet " ++
    "factors, respectively. Equal totals cancel the residue even when both are positive."
  body := #[
    text 320 35 "Which poles survive smoothing?" 33 ink 700 "middle",
    text 42 94 "Integral converges" 25 teal 700,
    arrow 412 94 600 94 teal 4, circle 412 94 7 white teal,
    text 42 146 "Continuation" 25 blue 700,
    arrow 245 146 600 146 blue 4, circle 245 146 7 white blue,
    hypotheticalMark 370 146,
    line 245 175 600 175 muted,
    line 245 169 245 183 muted, line 328.5 169 328.5 183 muted, line 412 169 412 183 muted,
    text 245 204 "0" 25 muted 400 "middle", text 328.5 204 "½" 25 muted 400 "middle",
    text 412 204 "1" 25 muted 400 "middle", text 599 204 "Real part" 24 muted 400 "end",
    rect 24 245 592 310 tealTint,
    text 44 278 "Absolute convergence" 28 teal 700,
    text 590 278 "Re s > 1" 27 teal 700 "end",
    text 44 334 "Dirichlet series" 25 ink 600,
    formula 320 384 29 ["∑", subscript "n≥1", " λ(n)n", superscript "−s",
      " = s/[φ(q)(s − 1)] + G", subscript "q", "(s)"],
    line 44 422 596 422 white 3,
    text 44 459 "Laplace integral" 25 ink 600,
    formula 320 510 28 ["∫₀", superscript "∞", " R", subscript "q", "(eᵛ)e", superscript "(1−s)v",
      " dv = [G", subscript "q", "(s)/s − c", subscript "q", "]/(s − 1)"],
    rect 24 577 592 166 amberTint,
    text 44 609 "Removable singularity at one" 27 amber 700,
    formula 320 661 29 ["G", subscript "q", "(1) = c", subscript "q"],
    formula 320 708 29 ["Φ", subscript "q", "(1) = (G", subscript "q", "(s)/s)′|", subscript "s=1"],
    rect 24 767 592 369 blueTint,
    text 44 799 "Meromorphic continuation" 27 blue 700,
    text 44 846 "Residues for Re ρ > 0,  ρ ≠ 1" 25 ink 400,
    formula 320 899 29 ["Res", subscript "ρ", " G", subscript "q", " = (W", subscript "ρ",
      " − U", subscript "ρ", ")/φ(q)"],
    formula 320 955 29 ["Res", subscript "ρ", " Φ", subscript "q", " = (U", subscript "ρ",
      " − W", subscript "ρ", ")/[φ(q)ρ(1 − ρ)]"],
    line 44 994 596 994 white 3,
    hypotheticalMark 58 1039,
    text 82 1039 "Hypothetical point with ½ < Re ρ < 1" 25 ink 600,
    formula 320 1096 29 ["Possible simple pole only if U", subscript "ρ", " ≠ W", subscript "ρ"]]

private def kernel (z t : Float) : Float := max (1 / t - 1 / z) 0

private def cutoffChart : Picture := Id.run do
  let upper : Plot.Frame := {
    xMin := 0.8, xMax := 6.2, yMin := -0.07, yMax := 0.81,
    left := 94, top := 222, width := 486, height := 233 }
  let lower := { upper with top := 620, height := 134, yMin := -0.29, yMax := 0.04 }
  let inputs := #[1, 2, 3, 4, 5, 6]
  let ticks := inputs.map fun n => (n.toFloat, toString n)
  let short := kernel 2
  let long := kernel 4
  let diff := fun t => short t - long t
  -- Thirty-two segments per integer interval put both breakpoints on sampled vertices.
  let curves := upper.clip #[
    upper.curve long 1 6 160 blue 4,
    upper.curve short 1 6 160 teal 4 .dashed,
    upper.samples long inputs 8 white blue,
    upper.samples short inputs 3.8 teal teal]
  let difference := lower.clip #[
    lower.curve diff 1 6 160 amber 4,
    lower.samples diff inputs 4.5 amber amber]
  return group #[
    upper.axes ticks #[(0, "0"), (0.25, "¼"), (0.5, "½"), (0.75, "¾")],
    curves,
    lower.axes ticks #[(0, "0"), (-0.125, "−⅛"), (-0.25, "−¼")],
    difference]

/-- Two illustrative cutoffs, drawn from the actual positive-part kernel on a common t-axis. -/
def cutoffKernel : Scene where
  id := "cutoff-kernel"
  height := 965
  title := "How the cutoff changes the kernel"
  desc :=
    "For t at least one, the kernel with cutoff z is the positive part of 1/t minus 1/z. Two " ++
    "curves show illustrative cutoffs x = 2 and x₁ = 4. Integer inputs are marked. The dashed " ++
    "curve with filled dots vanishes at two. The solid curve with open circles remains positive " ++
    "until four. At t = 1 their respective weights are one half and three quarters. At two they " ++
    "are zero and one quarter, and at three they are zero and one twelfth. Both are zero from four " ++
    "onward. The lower graph gives the short-cutoff weight minus the long one. It stays at minus " ++
    "one quarter up to two, rises as one quarter minus 1/t up to four, and stays at zero " ++
    "thereafter."
  caption :=
    "Each curve gives a kernel weight at a real input t. Multiply the integer samples by λ(n) and " ++
    "sum to obtain the smoothed sum. The signed remainder also subtracts the logarithmic main term " ++
    "and the centering constant."
  body := #[
    text 320 35 "How the cutoff changes the kernel" 32 ink 700 "middle",
    formula 320 92 31 ["K", subscript "z", "(t) = max(1/t − 1/z, 0)"],
    text 320 140 "Illustrative cut-offs" 26 muted 600 "middle",
    text 43 194 "Kernel weight" 26 ink 700,
    line 260 195 301 195 teal 4 .dashed, circle 281 195 3.8 teal teal,
    text 313 195 "x = 2" 25 teal 700,
    line 423 195 464 195 blue 4, circle 444 195 8 white blue,
    text 476 195 "x₁ = 4" 25 blue 700,
    cutoffChart,
    text 580 514 "Input t" 24 muted 400 "end",
    line 40 548 600 548 outline 1,
    formula 317 582 30 ["Difference   K", subscript "2", "(t) − K", subscript "4", "(t)"] amber,
    text 580 814 "Input t" 24 muted 400 "end",
    rect 32 842 576 95 amberTint,
    text 320 872 "Constant to 2, then rising to zero" 25 amber 700 "middle",
    text 320 911 "Between the cut-offs, the difference is ¼ − 1/t." 24 ink 400 "middle"]

end GRHBlueprint.Diagrams
