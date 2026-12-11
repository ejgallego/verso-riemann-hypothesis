import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

/-- A top-down reading map. Arrows run from a supporting step toward its conclusion. -/
def spine : Scene where
  id := "spine"
  height := 783
  title := "The proof at a glance"
  desc :=
    "Reading down, five public results in chapter 1 follow from nonvanishing for real part " ++
    "greater than one half, with the principal-character pole at one excluded, and its criterion " ++
    "in chapter 2. The one-sided bound, also in chapter 2, supplies the estimate required by the " ++
    "criterion. It follows from the main inequality in chapter 3, which uses three branches. " ++
    "Theorem A(a) controls size in chapters 4 and 5. Theorems B and A(b) provide spanning and " ++
    "index bounds in chapters 4 through 6 and chapter 12. Theorem C gives the determinant lower " ++
    "bound in chapters 7 and 8. Data, prime sums, and remainders in chapters 9 through 11 and " ++
    "lattices and heights in chapters 12 and 13 feed the three branches. The data, sums, and " ++
    "remainders also feed the main inequality and the one-sided bound directly. " ++
    "Arrows lead from inputs toward conclusions."
  caption :=
    "Read from the public conclusions down through the steps they use. Arrows point from each " ++
    "input to the step it supports. Select a box to open its chapter."
  interactive := true
  body := #[
    text 320 34 "The proof at a glance" 32 ink 700 "middle",
    link "Zeros-on-the-critical-line/" "5 public results, Chapter 1" #[
      rect 32 64 576 55 tealTint teal,
      text 286 91 "5 public results" 28 teal 700 "middle",
      text 580 91 "Ch. 1" 22 teal 600 "end"],
    arrow 320 144 320 122 teal 3,
    link "The-one-sided-bound-and-nonvanishing/#--informal-preview-grh_half_plane--statement"
        "Zero-free half-plane and criterion, Chapter 2" #[
      rect 32 147 576 55 blueTint blue,
      text 282 174 "Zero-free half-plane and criterion" 26 blue 700 "middle",
      text 580 174 "Ch. 2" 22 blue 600 "end"],
    arrow 320 227 320 205 blue 3,
    link "The-one-sided-bound-and-nonvanishing/#--informal-preview-one_sided_bound--statement"
        "One-sided bound, Chapter 2" #[
      rect 32 230 576 55 blueTint blue,
      text 286 257 "One-sided bound" 27 blue 700 "middle",
      text 580 257 "Ch. 2" 22 blue 600 "end"],
    arrow 320 310 320 288 blue 3,
    link "The-main-inequality/" "Main inequality, Chapter 3" #[
      rect 32 313 576 55 tealTint teal,
      text 286 340 "Main inequality" 28 teal 700 "middle",
      text 580 340 "Ch. 3" 22 teal 600 "end"],
    arrow 320 394 320 371 teal 3,
    line 114 394 526 394 teal 2,
    line 114 394 114 413 teal 2,
    line 320 394 320 413 teal 2,
    line 526 394 526 413 teal 2,
    link "The-seesaw-identity-and-bounds-for-the-composite-lift/"
        "Theorem A(a), upper size, Chapter 5" #[
      rect 24 416 180 150 blueTint blue,
      text 114 440 "Theorem A(a)" 23 blue 700 "middle",
      text 114 476 "Upper size" 24 ink 600 "middle",
      text 114 544 "Ch. 4–5" 22 muted 400 "middle"],
    link "Short-forms-and-enough-forms/" "Theorems B and A(b), span and index, Chapter 4" #[
      rect 212 416 216 150 blueTint blue,
      text 320 440 "Theorems B + A(b)" 22 blue 700 "middle",
      text 320 476 "Span and index" 23 ink 600 "middle",
      text 320 544 "Ch. 4–6, 12" 22 muted 400 "middle"],
    link "Integral-forms-are-long/" "Theorem C, determinant lower bound, Chapter 7" #[
      rect 436 416 180 150 blueTint blue,
      text 526 440 "Theorem C" 24 blue 700 "middle",
      text 526 476 "Determinant" 22 ink 600 "middle",
      text 526 510 "lower bound" 22 ink 600 "middle",
      text 526 544 "Ch. 7–8" 22 muted 400 "middle"],
    arrow 114 593 114 569 teal 2,
    arrow 320 593 320 569 teal 2,
    arrow 526 593 526 569 teal 2,
    line 114 593 526 593 teal 2,
    line 320 593 320 625 teal 2,
    line 13 611 320 611 teal 2,
    line 13 611 13 737 teal 2,
    line 13 737 29 737 teal 2,
    line 611 656 628 656 teal 2,
    line 628 257 628 656 teal 2,
    arrow 628 340 611 340 teal 2,
    arrow 628 257 611 257 teal 2,
    link "Admissible-data-and-the-target-lattice/" "Data, prime sums, and remainders, Chapter 9" #[
      rect 32 628 576 57 tealTint teal,
      text 55 656 "Data, prime sums, remainders" 25 teal 700,
      text 580 656 "Ch. 9–11" 22 teal 600 "end"],
    link "Twisted-lattices/" "Lattices and heights, Chapter 12" #[
      rect 32 709 576 57 tealTint teal,
      text 55 737 "Lattices and heights" 25 teal 700,
      text 580 737 "Ch. 12–13" 22 teal 600 "end"]]

/-- Place classes determine the two weights used in the order-a sum. -/
def places : Scene where
  id := "places"
  height := 621
  title := "Two place sets and two weight values"
  desc :=
    "The infinite places of E are identified with units modulo q one. The a-places are all " ++
    "places of class one modulo q zero. Their place weight is a over x one. The b-places " ++
    "form a sparse subset of class minus one and have weight b equal to a over x. The remaining " ++
    "places in class minus one and all other classes have weight a over x one. In the prime " ++
    "sums at the a-places, the derivative order is a equal to x times b. Each term uses the " ++
    "weight of a translated place. Weight b gives the cut-off x, and weight a over x one " ++
    "gives the cut-off x one."
  caption :=
    "The a-places and b-places are disjoint. In the order-a prime sum at an a-place, the weight " ++
    "is evaluated at the translated place in each term. The positive part with weight b vanishes " ++
    "beyond x. With weight a/x₁ it vanishes beyond x₁."
  body := #[
    text 320 35 "Two place sets, two weight values" 31 ink 700 "middle",
    text 320 75 "Infinite places of E as units modulo q₁" 24 muted 400 "middle",
    rect 31 102 578 91 tealTint teal,
    text 53 130 "a-places" 29 ink 700,
    text 53 168 "τ ≡ 1 mod q₀" 23 ink,
    text 582 139 "Weight a/x₁" 25 teal 700 "end",
    rect 31 213 578 155 blueTint blue,
    text 52 240 "Class −1" 26 blue 700,
    text 582 240 "τ ≡ −1 mod q₀" 23 blue 400 "end",
    rect 49 266 260 87 amberTint amber,
    text 179 290 "b-places (sparse)" 25 amber 700 "middle",
    text 179 328 "b = a/x" 26 amber 700 "middle",
    rect 331 266 260 87 white outline,
    text 461 290 "Remaining in class −1" 22 ink 600 "middle",
    text 461 328 "Weight a/x₁" 25 teal 700 "middle",
    rect 31 389 578 63 blueTint outline,
    text 53 420 "Other residue classes" 24 blue 600,
    text 582 420 "Weight a/x₁" 25 teal 700 "end",
    line 31 477 609 477 outline 2,
    text 320 505 "Prime sums at a-places" 25 teal 700 "middle",
    text 320 545 "Long order a = xb" 27 ink 700 "middle",
    text 165 587 "Weight b → cut-off x" 23 amber 600 "middle",
    text 470 587 "Weight a/x₁ → cut-off x₁" 22 teal 600 "middle"]

namespace Spanning

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
private def st : Style := {}
private def T (s : String) : Box := Box.text st s
private def dT : Box := sub st (T "d") (T "T")

/-- The missing dimension, `d_T − n ≤ 4d_T/b²`. -/
private def missing : Box :=
  hbox [dT, op st "−", T "n", op st "≤", frac st (sub st (T "4d") (T "T")) (sup st (T "b") (T "2"))]
private def half : Box := hbox [T "In particular,", wordSpace st, T "n", op st "≥", frac st dT (T "2")]

/-- Three overlapping schematic bands, placed as in the hand-drawn figure, under the panel heading. -/
private def bands : Picture :=
  withEnvelope (Envelope.ofBounds ⟨-266, -77⟩ ⟨266, 0⟩) (group #[
    rect (72 - 320) 0 289 15 tealTint teal 7,
    rect (203 - 320) 32 298 15 white blue 7,
    rect (131 - 320) 62 327 15 tealTint teal 7])

/-- The target split into the combined span and the (enlarged) gap. -/
private def coverage : Picture :=
  withEnvelope (Envelope.ofBounds ⟨-278, -62⟩ ⟨278, 0⟩) (group #[
    rect (-278) 0 556 62 white outline 0,
    rect (-277) 1 431 60 blueTint .transparent 0,
    rect 154 1 123 60 amberTint .transparent 0,
    line 154 1 154 61 amber 2,
    text (254 - 320) 31 "Combined span" 28 blue 700 "middle",
    text (535 - 320) 31 "Gap" 27 amber 700 "middle"])

/-- The figure as one column centred on the origin, with the arrow between named anchors. -/
def composed : Picture :=
  let col := vsep 0 [
    label "Selected translates span most of the target" 27 ink 700,
    gap 18,
    namedWithAnchors `images <| panel blueTint (border := blue) (w := some 572) (padY := 14)
      [(.center, label "Poincaré images (schematic)" 26 blue 700), (.center, bands)],
    gap 34,
    namedWithAnchors `target (mathLabel 28 ["Target dimension d", subscript "T"] blue),
    gap 16, coverage, gap 18,
    math missing 28 amber,
    gap 12,
    math half 28]
  arrowBetween col `images.south `target.north blue

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Spanning

/-- The selected translated images span all but a small part of the target. -/
def spanning : Scene where
  id := "spanning"
  height := Spanning.canvasHeight
  title := "Selected translates span most of the target"
  desc :=
    "The overlapping bars schematically represent normalized Poincaré images. Their number " ++
    "need not equal the number of selected translates. The second-moment estimate is used to " ++
    "select a finite set of translates. On the ramified source, the span of all their images has " ++
    "dimension n in a target of dimension d sub T. Its dimension is at least the product of " ++
    "d sub T and one minus four over b squared. The missing dimension is at most four times " ++
    "d sub T over b squared. At the chosen scale the span has at least half the target " ++
    "dimension. The drawn gap is enlarged for readability."
  caption :=
    "The spreading estimate lets the greedy construction add translates that reduce the " ++
    "missing dimension for the full source. Restricting to the ramified source can cost " ++
    "additional dimensions. The bounds apply to the span of all selected images. The number of " ++
    "overlapping bands is schematic, and the gap is enlarged for readability."
  body := #[Spanning.composed.translate 320
    (-(Spanning.margin + Compose.ext Spanning.composed Illuminate.Vec2.north))]

namespace Twists

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
/-- Width of the full-width panels, and of each twist panel. -/
private def column : Float := 534
private def half : Float := 246
private def st : Style := {}
private def T (s : String) : Box := Box.text st s

/-- `‖ι(det u)‖_ℓ ≥ ℓ^{−e(ℓ)}`, with the norm bars stretched past the parentheses. -/
private def norm : Box :=
  let bars : Style := { st with delimGap := 0.12 }
  hbox [sub st (delim bars "‖" "‖" (T "ι(det u)")) (T "ℓ"), op st "≥", sup st (T "ℓ") (T "−e(ℓ)")]

private def twist (prime : String) : Picture :=
  panel tealTint (border := teal) (w := some half) (padY := 14) (spacing := 12)
    [(.center, mathLabel 29 ["Θ", subscript prime, " z", subscript "i"] teal),
     (.center, label "Integral at ι" 24 teal 600)]

/-- The figure as one column centred on the origin. Arrows and the branch join named anchors. -/
def composed : Picture :=
  let col := vsep 0 [
    label "One matrix for every allowed twist" 31 ink 700,
    gap 18,
    namedWithAnchors `pair <| panel blueTint (border := blue) (w := some column) (padY := 12)
      (spacing := 10)
      [(.center, label "Fix a pair ι ∣ ℓ" 27 blue 700), (.center, label "and a finite family y" 22 ink)],
    gap 30,
    namedWithAnchors `matrix <| panel tealTint (border := teal) (w := some column) (padY := 14)
      [(.center, mathLabel 28 ["One matrix u over 𝒪", subscript "ι"] teal),
       (.center, label "u may depend on ι" 23 muted),
       (.center, mathLabel 30 ["z", subscript "i", " = ∑", subscript "k", " u", subscript "ik",
         " y", subscript "k"]),
       (.center, math norm 30)],
    gap 30,
    namedWithAnchors `allowed <| panel blueTint (border := blue) (w := some column) (padY := 12)
      [(.center, label "Every twist allowed at ℓ" 27 blue 700)],
    gap 52,
    hsep (column - 2 * half) [namedWithAnchors `left (twist "ξ"), namedWithAnchors `right (twist "ξ′")],
    gap 24,
    panel amberTint (border := amber) (w := some column) (padY := 12) (spacing := 12)
      [(.center, label "For every finite prime set U" 23 amber 700),
       (.center, mathLabel 29 ["∑", subscript "ℓ∈U", " e(ℓ) log ℓ ≤ δ"]),
       (.center, label "e depends only on ℓ" 23 muted)]]
  let col := arrowBetween col `pair.south `matrix.north blue
  let col := arrowBetween col `matrix.south `allowed.north teal
  branch col `allowed.south [`left.north, `right.north] blue

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Twists

/-- At each prime and isomorphism pair one matrix works for every allowed twist. -/
def twists : Scene where
  id := "twists"
  height := Twists.canvasHeight
  title := "One matrix for every allowed twist"
  desc :=
    "An index bound for a finite family y requires a nonnegative loss e of ell for each prime " ++
    "ell. For each pair iota over ell, choose one square matrix u over the valuation ring on " ++
    "the complex field given by iota. Its row combinations are z sub i, the sum over k of " ++
    "u sub i k times y sub k. The normalized ell-adic norm of iota applied to its determinant " ++
    "is at least ell to the power minus e of ell. For every twist allowed at ell, the twisted " ++
    "lift of each z sub i is integral at iota. The branches represent arbitrary allowed twists. " ++
    "The matrix may vary with iota. Over every finite set U of primes, the sum of e of ell " ++
    "times log ell is at most delta."
  caption :=
    "The same matrix serves every allowed twist at the fixed pair. Its coefficients are in the " ++
    "valuation ring on ℂ induced by ι. The normalized ℓ-adic norm of ι applied to its determinant " ++
    "is at least ℓ to the power −e(ℓ), where the nonnegative loss e(ℓ) is shared by all pairs " ++
    "over ℓ. For the target lattice, an allowed twist has modulus norm prime to ℓ. The global " ++
    "logarithmic index bound is δ."
  body := #[Twists.composed.translate 320
    (-(Twists.margin + Compose.ext Twists.composed Illuminate.Vec2.north))]

end GRHBlueprint.Diagrams
