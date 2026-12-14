import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

namespace CriticalStrip

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
/-- Width of the title row, the plane and the two panels. -/
private def column : Float := 592
private def st : Style := {}
private def T (s : String) : Box := Box.text st s
/-- `1/2`, stacked. -/
private def half : Box := frac st (T "1") (T "2")
private def reS : Box := T "Re s"

/-- A point of the plane in drawing units, y down from the real axis. -/
private abbrev P := Float × Float

/-- Drawing x of the real part `re`. The strip `0 < Re s < 1` is 456 units wide. -/
private def x (re : Float) : Float := -248 + 456 * re
/-- The plane runs from `top` above the real axis to `bottom` below it. -/
private def top : Float := -124
private def bottom : Float := 120
/-- The hypothetical zero `s` in the left half of the strip, above the axis. -/
private def zero : P := (x 0.25, -61)
/-- `1 − s`: the half-turn of `p` about `1/2` on the real axis. -/
private def reflect (p : P) : P := (2 * x 0.5 - p.1, -p.2)

private def pole (p : P) : Picture := group #[
  line (p.1 - 8) (p.2 - 8) (p.1 + 8) (p.2 + 8) amber 3,
  line (p.1 - 8) (p.2 + 8) (p.1 + 8) (p.2 - 8) amber 3]

/-- `d` with a white backing, its top `gap` below the point `(cx, y)`. -/
private def below (cx y gap : Float) (d : Picture) (backing : Bool := false) : Picture :=
  let d := placeAt cx (y + gap + ext d Vec2.north) d
  if backing then
    let (w, h) := (Diagram.width d + 12, Diagram.height d + 6)
    group #[rect (cx - w / 2) (y + gap - 3) w h white .transparent 5, d]
  else d

/-- `d` with its bottom `gap` above the point `(cx, y)`. -/
private def above (cx y gap : Float) (d : Picture) : Picture :=
  placeAt cx (y - gap - ext d Vec2.south) d

/-- The strip, the critical line, the reflected pair and the pole, in strip coordinates. -/
private def plane : Picture :=
  let right := column / 2
  let partner := reflect zero
  let (dx, dy) := (partner.1 - zero.1, partner.2 - zero.2)
  let d := (dx * dx + dy * dy).sqrt
  let (ux, uy) := (dx / d * 10, dy / d * 10)
  let bracket := top - 13
  span column <| group #[
    rect (x 0) top (x 0.5 - x 0) (bottom - top) tealTint .transparent 0,
    rect (x 0.5) top (right - x 0.5) (bottom - top) blueTint .transparent 0,
    line (x 0) top (x 0) bottom outline 2 .dashed,
    line (x 1) top (x 1) bottom outline 2 .dashed,
    line (x 0.5) top (x 0.5) bottom teal 3 .dashed,
    line (x 0) bracket (x 1) bracket teal 2,
    line (x 0) (bracket - 6) (x 0) (bracket + 6) teal 2,
    line (x 1) (bracket - 6) (x 1) (bracket + 6) teal 2,
    above ((x 0 + x 1) / 2) bracket 9 (label "Open strip   0 < Re s < 1" 25 teal 700),
    arrow (-right) 0 right 0 muted 2,
    rightOf (x 0) (top + 18) 14 (label "Im s" 23 muted),
    below ((x 0.5 + right) / 2) top 12 (math (hbox [reS, op st ">", half]) 28 blue),
    below (x 0) 0 16 (label "0" 24 ink) (backing := true),
    below (x 0.5) 0 16 (math half 24 teal) (backing := true),
    below (x 1) 0 16 (label "1" 24 ink) (backing := true),
    leftOf right 25 0 (label "Re s" 22 muted),
    arrow (zero.1 + ux) (zero.2 + uy) (partner.1 - ux) (partner.2 - uy) teal 2,
    circle zero.1 zero.2 8 white teal,
    circle partner.1 partner.2 8 white blue,
    above zero.1 (zero.2 - 8) 9 (label "s for χ" 28 teal 700),
    below partner.1 (partner.2 + 8) 9 (math (sup st (T "1 − s for χ") (T "−1")) 28 blue),
    leftOf (x 0.5) (bottom - 24) 16 (label "Critical line" 23 teal 700),
    pole (x 1, 0)]

/-- The trivial zeros on their own scale, two units apart, with a tick at 0. -/
private def trivial (w : Float) : Picture :=
  let nx (k : Float) : Float := 233 + 62.5 * k
  span w <| group (#[leftOf (nx (-7.2)) 0 12 (label "…" 24 muted 700),
      arrow (nx (-7.2)) 0 (nx 0.6) 0 outline 2] ++
    ([-6, -4, -2].toArray.map fun k => circle (nx k) 0 7 blue) ++
    #[line (nx 0) (-9) (nx 0) 9 outline 2] ++
    ([("−6", -6), ("−4", -4), ("−2", -2), ("0", 0)].toArray.map fun (s, k) =>
      below (nx k) 0 18 (label s 24 ink)))

/-- The figure as one column centred on the origin. -/
def composed : Picture :=
  let inner := column - 40
  vsep 0 [
    row column (.left 0) (label "Functional-equation reflection" 32 ink 700), gap 20,
    plane, gap 16,
    span column ((label "Hypothetical pair reflected by s ↦ 1 − s" 25 ink 700).translate (x 0.5) 0),
    gap 20,
    panel amberTint (w := some column) (padX := 20) (padY := 14)
      [(.left 0, hsep 13 [pole (0, 0), label "Pole exception for principal χ at s = 1" 24 amber 700])],
    gap 18,
    panel blueTint (w := some column) (padX := 20) (padY := 14) (spacing := 22)
      [(.center, span inner (group #[row inner (.left 0) (label "Trivial zeros of ζ" 24 blue 700),
          let t := label "Separate scale" 22 muted; row inner (.left (inner - Diagram.width t)) t])),
       (.center, trivial inner)]]

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end CriticalStrip

/-- The diagonal joins points related by the half-turn around 1/2. Neither point is a claimed zero. -/
def criticalStrip : Scene where
  id := "critical-strip"
  height := CriticalStrip.canvasHeight
  title := "Functional-equation reflection in the critical strip"
  desc :=
    "The open strip lies between dashed vertical lines at real parts zero and one. The dashed " ++
    "critical line is at real part one half. A hypothetical zero s for chi lies in the left half " ++
    "of the strip above the real axis. Its functional-equation partner one minus s for inverse " ++
    "chi lies below the axis in the blue-shaded half-plane to the right of one half. The " ++
    "principal-character pole is at one on the real axis. On a separate scale, the inset marks " ++
    "the trivial zeros of zeta at minus six, minus four, and minus two, with a tick at zero " ++
    "and the pattern continuing left."
  caption :=
    "If a zero for χ were off the critical line in the open strip, its functional-equation " ++
    "partner for χ⁻¹ would have the opposite imaginary part. One of the pair would lie in the " ++
    "zero-free half-plane. The principal-character pole at 1 lies on the boundary of the strip. " ++
    "The inset plots zeta’s trivial zeros along the negative real axis on a separate scale."
  body := #[CriticalStrip.composed.translate 320
    (-(CriticalStrip.margin + Compose.ext CriticalStrip.composed Illuminate.Vec2.north))]

namespace Cancellation

open Illuminate Illuminate.Diagram Compose MathBox Box

/-- Column width inside the 640-unit canvas, and the margin above and below it. -/
private def column : Float := 592
private def margin : Float := 20
private def padX : Float := 20

private def st : Style := {}
private def T (s : String) : Box := Box.text st s
private def sp : Box := wordSpace st
private def op (s : String) : Box := Box.op st s
private def subT (base s : String) : Box := sub st (T base) (T s)
/-- `(n/d_T)`, stacked, in stretched parentheses. -/
private def ratio : Box := delim st "(" ")" (frac st (T "n") (subT "d" "T"))

private def lower : Box := hbox [paint teal (T "M"), op "−", subT "E" "C"]
private def lowerError : Box := hbox [subT "E" "C", op "=", T "3S"]
private def middle : Box := frac st (hbox [T "V", op "+", T "2δ"]) (subT "d" "T")
private def upper : Box :=
  hbox [paint teal (T "M"), paint amber (hbox [op "−", ratio, T "mR"]), op "+", subT "E" "AB"]
private def upperError : Box := hbox [subT "E" "AB", op "=", T "S", op "+", T "2I"]
private def cancelled : Box := hbox [ratio, T "mR", op "≤", subT "E" "C", op "+", subT "E" "AB"]
private def covered : Box := hbox [T "n", op "≥", frac st (hbox [T "7", subT "d" "T"]) (T "8"), sp, sp, T "⇒"]

private def heading (s : String) (color : Color) : Align × Picture := (.left 0, label s 24 color 700)
private def centred (d : Picture) : Align × Picture := (.center, d)
private def divider : Align × Picture := (.center, hrule (column - 2 * padX) white 2)
/-- A table row: the theorem name, then its bound at a fixed tab. -/
private def entry (name bound : String) : Align × Picture :=
  let w := column - 2 * padX
  (.center, Diagram.atop (row w (.left 0) (label name 24 blue 700)) (row w (.left 139) (label bound 25 ink)))
private def between : Picture := row column .center (label "≤" 29 muted 700)

/-- The figure as one column centred on the origin. Panel sizes, the gaps between them and the
canvas height follow from measured envelopes. -/
def composed : Picture := vsep 0 [
  row column (.left 0) (label "Cancel the common main amount" 32 ink 700),
  gap 16,
  panel tealTint (w := some column) (padY := 14) (spacing := 12)
    [heading "Lower bound · Theorem C" teal, centred (math lower 34), centred (math lowerError 28)],
  gap 8, between, gap 8,
  panel blueTint (w := some column) (padY := 12) [centred (math middle 33 blue)],
  gap 8, between, gap 8,
  panel tealTint (w := some column) (padY := 14) (spacing := 12)
    [heading "Upper bound · Theorems A and B" teal, centred (math upper 33),
      centred (math upperError 28)],
  gap 18,
  panel amberTint (w := some column) (padY := 14) (spacing := 12)
    [heading "After canceling M" amber, centred (math cancelled 32 amber), divider,
      centred (math covered 29 amber), centred (mathLabel 31 ["mR ≤ 56S ≤ f a (log b)⁵"] amber)],
  gap 18,
  panel blueTint (w := some column) (padY := 12) (spacing := 12)
    [entry "A(a)" "S = f a (log b)⁴", divider,
      entry "A(b) + B" "2I = 20 log(1 + 2b²) f a (log b)³", divider,
      entry "C" "3S = 3 f a (log b)⁴"]]

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Cancellation

/-- Compare the two bounds vertically to keep the arithmetic legible on a narrow page. -/
def cancellation : Scene where
  id := "cancellation"
  height := Cancellation.canvasHeight
  title := "Cancellation of the main amount"
  desc :=
    "Theorems A and B select n independent forms in a complex target space of dimension d " ++
    "subscript T. The chosen upper bound V is n times the quantity M minus mR plus S. It bounds " ++
    "the logarithm of the squared covolume of the untwisted lifts after each field automorphism " ++
    "is applied to their coordinates. The chosen upper bound delta is d subscript T times I. It " ++
    "bounds the family's logarithmic index. Divide V plus twice delta by the target dimension. " ++
    "Theorem C bounds this expression below by M minus E subscript C. Theorems A and B bound it " ++
    "above by M minus the product of mR and n divided by the target dimension, plus E subscript " ++
    "AB. M is the main amount, R is the signed total remainder, and m is the number of lifts. " ++
    "E subscript C equals 3S, and E subscript AB equals S plus 2I. Canceling M bounds the product " ++
    "of mR and the dimension ratio by the sum of the two error allowances. They are nonnegative, " ++
    "and n covers at least seven eighths of the target. The sum is at most 49S, so mR is at most 56S. Since log b is at least 56, this is at " ++
    "most f times a times the fifth power of log b. S is f times a times the fourth power of " ++
    "log b. 2I is 20 times " ++
    "the logarithm of one plus twice b squared, times f times a times the third power of log b."
  caption :=
    "Here m counts the lifts, M is the main amount, and R is the signed total remainder. For the " ++
    "same n independent target forms, choose V = n(M − mR + S) to bound the logarithm of the " ++
    "squared covolume of the untwisted lifts under every field automorphism. Choose δ as I " ++
    "times the target dimension to bound the family’s logarithmic index. Since n is at most " ++
    "the target dimension and M + S is nonnegative, the upper bound drops the ratio of n to " ++
    "that dimension from M + S and keeps it on the signed term −mR."
  body := #[Cancellation.composed.translate 320
    (-(Cancellation.margin + Compose.ext Cancellation.composed Illuminate.Vec2.north))]

end GRHBlueprint.Diagrams
