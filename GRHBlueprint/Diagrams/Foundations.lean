import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

namespace Spine

open Illuminate Illuminate.Diagram Compose

private def margin : Float := 18
/-- Width of the full-width boxes, and of the three theorem boxes with their gaps. -/
private def column : Float := 576
private def padX : Float := 28
/-- The side connectors run this far outside the column. -/
private def side : Float := 19
/-- Connectors stop this far short of a box. -/
private def inset : Float := 3

/-- A full-width chapter box: the title centred in the space left of its chapter tag. The link's
first child is the box outline, which the focus style thickens. -/
private def wide (name : Lean.Name) (href aria title : String) (color fill : Color) (tag : String) :
    Picture :=
  let t := label tag 22 color 600
  let content := hsep 12 [row (column - 2 * padX - Diagram.width t - 12) .center (label title 27 color 700), t]
  let h := Diagram.height content + 28
  namedWithAnchors name <| link href aria #[rect (-column / 2) (-h / 2) column h fill color, content]

/-- A theorem box's name and description, without its chapter tag. -/
private def top (name : String) (lines : List String) : Picture :=
  vsep 12 (label name 23 blue 700 :: lines.map (label · 23 ink 600))

/-- The three theorem boxes side by side, equally tall, with their chapter tags on one line. -/
private def theorems : Picture :=
  let boxes : List (Lean.Name × String × String × Float × Picture × String) := [
    (`sizeBox, "The-seesaw-identity-and-bounds-for-the-composite-lift/",
      "Theorem A(a), upper size, Chapters 4 and 5; opens Chapter 5", 172, top "Theorem A(a)" ["Upper size"], "Ch. 4–5"),
    (`spanBox, "Short-forms-and-enough-forms/",
      "Theorems B and A(b), span and index, Chapters 4 through 6 and 12; opens Chapter 4", 216,
      top "Theorems B + A(b)" ["Span and index"], "Ch. 4–6, 12"),
    (`determinantBox, "Integral-forms-are-long/",
      "Theorem C, determinant lower bound, Chapters 7 and 8; opens Chapter 7", 172,
      top "Theorem C" ["Determinant", "lower bound"], "Ch. 7–8")]
  let tall := boxes.foldl (fun m (_, _, _, _, t, _) => max m (Diagram.height t)) 0
  -- Envelopes include the 2-unit outline, so a 6-unit spacing leaves 8 between outlines and the
  -- row as wide as the full-width boxes.
  hsep 6 (boxes.map fun (name, href, aria, w, t, chapter) =>
    let content := vsep 0 [t, gap (tall - Diagram.height t + 18), label chapter 22 muted]
    let h := Diagram.height content + 28
    namedWithAnchors name <| link href aria #[rect (-w / 2) (-h / 2) w h blueTint blue, content])

/-- The roadmap as one column centred on the origin. Every connector joins named anchors. -/
def composed : Picture :=
  let col := vsep 0 [
    label "The proof at a glance" 32 ink 700, gap 22,
    wide `results "Zeros-on-the-critical-line/" "5 public results, Chapter 1" "5 public results"
      teal tealTint "Ch. 1", gap 28,
    wide `halfPlane "The-one-sided-bound-and-nonvanishing/#--informal-preview-grh_half_plane--statement"
      "Zero-free half-plane and criterion, Chapter 2" "Zero-free half-plane and criterion"
      blue blueTint "Ch. 2", gap 28,
    wide `oneSided "The-one-sided-bound-and-nonvanishing/#--informal-preview-one_sided_bound--statement"
      "One-sided bound, Chapter 2" "One-sided bound" blue blueTint "Ch. 2", gap 28,
    wide `main "The-main-inequality/" "Main inequality, Chapter 3" "Main inequality"
      teal tealTint "Ch. 3", gap 46,
    theorems, gap 58,
    wide `data "Admissible-data-and-the-target-lattice/"
      "Data, prime sums, and remainders, Chapters 9 through 11; opens Chapter 9"
      "Data, prime sums, remainders" teal tealTint "Ch. 9–11", gap 24,
    wide `lattices "Twisted-lattices/"
      "Lattices and heights, Chapters 12 and 13; opens Chapter 12" "Lattices and heights"
      teal tealTint "Ch. 12–13"]
  let col := arrowBetween col `halfPlane.north `results.south teal (inset := inset)
  let col := arrowBetween col `oneSided.north `halfPlane.south blue (inset := inset)
  let col := arrowBetween col `main.north `oneSided.south blue (inset := inset)
  let col := merge col [`sizeBox.north, `spanBox.north, `determinantBox.north] `main.south teal
    (head := 3) (inset := inset)
  let inputs := [`sizeBox.south, `spanBox.south, `determinantBox.south]
  let bar := branchLevel (anchorAt col `data.north) (inputs.map (anchorAt col)) inset
  let col := branch col `data.north inputs teal (head := 2) (inset := inset)
  -- Lattices and heights join the bar to the three theorems along the left side.
  let west := anchorAt col `lattices.west
  let leftX := -column / 2 - side
  let col := polyline col [⟨west.x - inset, west.y⟩, ⟨leftX, west.y⟩, ⟨leftX, bar⟩,
    ⟨(anchorAt col `sizeBox.south).x, bar⟩] teal
  -- The data also feed the main inequality and the one-sided bound, along the right side.
  let east := anchorAt col `data.east
  let rightX := column / 2 + side
  let col := polyline col [⟨east.x + inset, east.y⟩, ⟨rightX, east.y⟩,
    ⟨rightX, (anchorAt col `oneSided.east).y⟩] teal
  [`main.east, `oneSided.east].foldl (init := col) fun col n =>
    let q := anchorAt col n
    arrowFrom col ⟨rightX, q.y⟩ ⟨q.x + inset, q.y⟩ teal

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Spine

/-- A top-down reading map. Arrows run from a supporting step toward its conclusion. -/
def spine : Scene where
  id := "spine"
  height := Spine.canvasHeight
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
    "input to the step it supports. In the web edition, select a box to open its chapter."
  interactive := true
  body := #[Spine.composed.translate 320
    (-(Spine.margin + Compose.ext Spine.composed Illuminate.Vec2.north))]

namespace Places

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
/-- Width of the three class panels and the rule. -/
private def column : Float := 578
private def padX : Float := 22
private def st : Style := {}
private def T (s : String) : Box := Box.text st s
private def x₁ : Box := sub st (T "x") (T "1")
/-- `Weight a/x₁`, with the weight stacked. Labels with a real script are set at 28, so the
script stays at least 12 px wide at 390 px. -/
private def weightA : Box := hbox [T "Weight", wordSpace st, frac st (T "a") x₁]
private def bWeight : Box := hbox [T "b", op st "=", frac st (T "a") (T "x")]

/-- `d` with its envelope's vertical centre on the origin. -/
private def centred (d : Picture) : Picture :=
  d.translate 0 (-(ext d Vec2.north - ext d Vec2.south) / 2)

/-- A box of width `w` and height `h` around `content`, centred in it. -/
private def card (w h : Float) (fill border : Color) (content : Picture) : Picture :=
  withEnvelope (Envelope.ofBounds ⟨-w / 2, -h / 2⟩ ⟨w / 2, h / 2⟩)
    (group #[rect (-w / 2) (-h / 2) w h fill border, centred content])

/-- `left` set from the left edge and `right` against the right edge of a row of width `w`, both
centred vertically. `left` is drawn first, so it comes first in reading order. -/
private def spread (w : Float) (left right : Picture) : Picture :=
  Diagram.atop (row w (.left (w - Diagram.width right)) (centred right)) (row w (.left 0) (centred left))

/-- Left-aligned lines. -/
private def lines (ds : List Picture) (spacing : Float) : Picture :=
  let w := ds.foldl (fun m d => max m (Diagram.width d)) 0
  vsep spacing (ds.map (row w (.left 0)))

/-- A class panel: its content spread across the column, `pad` above and below. -/
private def classPanel (fill border : Color) (pad : Float) (content : Picture) : Picture :=
  card column (Diagram.height content + 2 * pad) fill border content

/-- The two weights and their cut-offs, one per line, aligned on the arrows. -/
private def cutoffs : Picture :=
  let rows : List (Box × Box × Color) := [
    (T "Weight b", hbox [op st "→", T "cut-off x"], amber),
    (weightA, hbox [op st "→", T "cut-off", wordSpace st, x₁], teal)]
  let lw := rows.foldl (fun m (l, _, _) => max m l.width) 0
  let rw := rows.foldl (fun m (_, r, _) => max m r.width) 0
  vsep 14 (rows.map fun (l, r, color) =>
    math (hbox [kern (lw - l.width), l, r, kern (rw - r.width)]) 28 color)

/-- The figure as one column centred on the origin. -/
def composed : Picture :=
  let inner := column - 2 * padX
  let sub := (column - 2 * 18 - 22) / 2
  let pair := [(label "b-places (sparse)" 25 amber 700, math bWeight 28 amber, amberTint, amber),
    (label "Remaining in class −1" 22 ink 600, math weightA 28 teal, white, outline)]
  let tall := pair.foldl (fun m (a, b, _, _) => max m (Diagram.height (vsep 14 [a, b]))) 0
  vsep 0 [
    label "Two place sets, two weight values" 31 ink 700, gap 14,
    label "Infinite places of E as units modulo q₁" 24 muted, gap 20,
    classPanel tealTint teal 14 <| spread inner
      (lines [label "a-places" 29 ink 700, label "τ ≡ 1 mod q₀" 23 ink] 12) (math weightA 28 teal),
    gap 20,
    classPanel blueTint blue 16 <| vsep 16 [
      spread (column - 2 * 21) (label "Class −1" 26 blue 700) (label "τ ≡ −1 mod q₀" 23 blue),
      hsep 22 (pair.map fun (a, b, fill, border) => card sub (tall + 26) fill border (vsep 14 [a, b]))],
    gap 20,
    classPanel blueTint outline 12 <| spread inner (label "Other residue classes" 24 blue 600)
      (math weightA 28 teal),
    gap 24, hrule column outline 2, gap 22,
    label "Prime sums at a-places" 25 teal 700, gap 16,
    label "Long order a = xb" 27 ink 700, gap 18,
    cutoffs]

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Places

/-- Place classes determine the two weights used in the order-a sum. -/
def places : Scene where
  id := "places"
  height := Places.canvasHeight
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
  body := #[Places.composed.translate 320
    (-(Places.margin + Compose.ext Places.composed Illuminate.Vec2.north))]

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
