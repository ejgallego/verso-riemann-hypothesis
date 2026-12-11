import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

private def pole (x y : Float) : Picture := group #[
  line (x - 8) (y - 8) (x + 8) (y + 8) amber 3,
  line (x - 8) (y + 8) (x + 8) (y - 8) amber 3]

/-- The diagonal joins points related by the half-turn around 1/2. Neither point is a claimed zero. -/
def criticalStrip : Scene where
  id := "critical-strip"
  height := 626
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
  body := #[
    text 24 30 "Functional-equation reflection" 32 ink 700,
    text 300 76 "Open strip   0 < Re s < 1" 25 teal 700 "middle",
    line 72 95 528 95 teal 2,
    line 72 89 72 101 teal 2,
    line 528 89 528 101 teal 2,
    rect 72 108 228 242 tealTint .transparent 0,
    rect 300 108 326 242 blueTint .transparent 0,
    line 72 108 72 350 outline 2 .dashed,
    line 528 108 528 350 outline 2 .dashed,
    line 300 108 300 350 teal 3 .dashed,
    arrow 26 232 620 232 muted 2,
    text 88 126 "Im s" 23 muted,
    text 449 132 "Re s > ½" 28 blue 700 "middle",
    rect 55 244 34 27 white .transparent 5,
    rect 283 244 34 27 white .transparent 5,
    rect 511 244 34 27 white .transparent 5,
    text 72 257 "0" 24 ink 400 "middle",
    text 300 257 "½" 24 teal 700 "middle",
    text 528 257 "1" 24 ink 400 "middle",
    text 616 257 "Re s" 22 muted 400 "end",
    arrow 194 176 406 288 teal 2,
    circle 184 171 8 white teal,
    circle 416 293 8 white blue,
    text 181 148 "s for χ" 24 teal 700 "middle",
    text 418 323 "1 − s for χ⁻¹" 24 blue 700 "middle",
    text 284 328 "Critical line" 23 teal 700 "end",
    pole 528 232,
    text 300 375 "Hypothetical pair reflected by s ↦ 1 − s" 25 ink 700 "middle",
    rect 24 405 592 54 amberTint,
    pole 48 432,
    text 69 432 "Pole exception for principal χ at s = 1" 24 amber 700,
    rect 24 477 592 130 blueTint,
    text 47 502 "Trivial zeros of ζ" 24 blue 700,
    text 590 502 "Separate scale" 22 muted 400 "end",
    text 74 548 "…" 24 muted 700 "middle",
    arrow 102 548 590 548 outline 2,
    circle 178 548 7 blue,
    circle 303 548 7 blue,
    circle 428 548 7 blue,
    line 553 539 553 557 outline 2,
    text 178 578 "−6" 24 ink 400 "middle",
    text 303 578 "−4" 24 ink 400 "middle",
    text 428 578 "−2" 24 ink 400 "middle",
    text 553 578 "0" 24 ink 400 "middle"]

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
