import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

namespace RemainderTerms

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
/-- Width of the row panels and the two summary panels. -/
private def column : Float := 604
private def padX : Float := 20
private def inner : Float := column - 2 * padX
/-- Every label with a real script is set at 28, so the script stays at least 12 px on a 390 px
screen. -/
private def mathSize : Nat := 28
private def st : Style := {}
private def T (s : String) : Box := Box.text st s
private def S (base script : String) : Box := sub st (T base) (T script)
private def x₁ : Box := S "x" "1"
private def logOf (z : Box) : Box := hbox [T "log", wordSpace st, z]
private def call (f z : Box) : Box := hbox [f, T "(", kern 0.07, z, kern 0.07, T ")"]
private def R₁ (z : Box) : Box := call (S "R" "1") z
private def Rq (z : Box) : Box := call (S "R" "q") z
private def φ : Box := T "φ"
private def cq : Box := S "c" "q"

/-- `sign` followed by a stretched `(log z/φ + c_q)`, with `c_q` painted amber, and the offset (em)
of `c_q` from the start of the box. -/
private def classTerm (sign : String) (z : Box) : Box × Float :=
  let body := [frac st (logOf z) φ, op st "+"]
  let b := hbox [T sign, delim st "(" ")" (hbox (body ++ [cq.paint amber]))]
  (b, (T sign).width + FigureFont.width 1 st.bold "(" + (hbox body).width)

/-- `d` with its envelope's vertical centre on the origin. -/
private def centred (d : Picture) : Picture :=
  d.translate 0 (-(ext d Vec2.north - ext d Vec2.south) / 2)

/-- `left` set from the left edge and `right` against the right edge of a row of width `w`, on one
baseline. `left` is drawn first, so it comes first in reading order. -/
private def spread (w : Float) (left right : Picture) : Picture :=
  Diagram.atop (row w (.left (w - Diagram.width right)) right) (row w (.left 0) left)

/-- A rounded box of width `column` around `content`, `pad` above and below. -/
private def card (fill border : Color) (pad : Float) (content : Picture) : Picture :=
  let h := Diagram.height content + 2 * pad
  withEnvelope (Envelope.ofBounds ⟨-column / 2, -h / 2⟩ ⟨column / 2, h / 2⟩)
    (group #[rect (-column / 2) (-h / 2) column h fill border, centred content])

/-- `main` with an invisible named mark over the ink of its `c_q`, which starts `at` em into the
box, so the cancellation connector can end at that term. -/
private def marked (name : Lean.Name) (main : Box) (at_ : Float) : Picture :=
  let fs := mathSize.toFloat
  let w := cq.width * fs
  let h := (cq.ascent + cq.descent) * fs
  let x := -main.width * fs / 2 + at_ * fs + w / 2
  -- The box's alphabetic baseline lies `central` em below the picture's origin.
  let y := -Compose.central * fs + (cq.ascent - cq.descent) * fs / 2
  let mark := (namedWithAnchors name (Diagram.strut (Envelope.ofBounds ⟨-w / 2, -h / 2⟩ ⟨w / 2, h / 2⟩))).translate x y
  Diagram.atop (math main mathSize) mark

/-- One signed window: its label, then its remainder and its main term on one baseline. -/
private def window (title : Box) (accent fill : Color) (rem : Box) (main : Picture) : Picture :=
  card fill accent 14 <| vsep 12 [row inner (.left 0) (math title mathSize accent),
    spread inner (math rem mathSize) main]

def composed : Picture :=
  let (main₂, at₂) := classTerm "+B" (T "x")
  let (main₃, at₃) := classTerm "−B" x₁
  let rows := vsep 0 [
    spread inner (label "Remainder" 24 muted 700) (label "Main term" 24 muted 700),
    gap 10,
    window (hbox [T "All n,", wordSpace st, T "+A at", wordSpace st, x₁]) blue blueTint
      (hbox [T "+A", wordSpace st, R₁ x₁])
      (math (hbox [T "+A(", logOf x₁, op st "+", S "c" "1", T ")"]) mathSize),
    gap 16,
    window (hbox [T "Class 1,", wordSpace st, T "+B at x"]) teal tealTint
      (hbox [T "+B", wordSpace st, Rq (T "x")]) (marked `cq₂ main₂ at₂),
    namedWithAnchors `between (gap 48),
    window (hbox [T "Class 1,", wordSpace st, T "−B at", wordSpace st, x₁])
      teal tealTint (hbox [T "−B", wordSpace st, Rq x₁]) (marked `cq₃ main₃ at₃)]
  let top := anchorAt rows `cq₂.south
  let bottom := anchorAt rows `cq₃.north
  -- Centred in the gap between the two class windows.
  let gapY := (anchorAt rows `between).y
  let cancel := math (hbox [T "±B", wordSpace st, cq, wordSpace st, T "cancel"]) mathSize amber
  let rows := Diagram.compose rows (group #[
    line top.x (-(top.y - 4)) bottom.x (-(bottom.y + 4)) amber 2.5,
    leftOf top.x (-gapY) 12 (centred cancel)])
  vsep 0 [
    label "Why three remainder terms survive" 31 ink 700, gap 12,
    label "Order-a prime sums over the a-places, divided by a" 23 muted, gap 14,
    math (hbox [T "A = #", S "Φ" "a", T ",", space 0.6, T "B = #", S "Φ" "b", T ",", space 0.6,
      T "q =", wordSpace st, S "q" "0", T ",", space 0.6, T "φ = φ(q)"]) mathSize muted,
    gap 22, rows, gap 22,
    card white blue 16 <| vsep 14 [
      row inner (.left 0) (label "Sum of the main-term column" 24 blue 700),
      row inner (.left 0) (math (hbox [T "A", op st "·", frac st (T "mainPrimeSum") (T "a")]) mathSize),
      row inner (.left 0) (math (hbox [T "=", wordSpace st, T "A(", logOf x₁, op st "+", S "c" "1", T ")",
        op st "+", T "B", kern 0.08, frac st (hbox [logOf (T "x"), op st "−", logOf x₁]) φ]) mathSize)],
    gap 16,
    card amberTint amber 16 <| vsep 14 [
      row inner (.left 0) (label "Subtract it and restore the factor a" 24 amber 700),
      row inner (.left 0) (math (T "totalRemainder") mathSize),
      row inner (.left 0) (math (hbox [T "=", wordSpace st, T "a[A", wordSpace st, R₁ x₁, op st "+",
        T "B(", Rq (T "x"), op st "−", Rq x₁, kern 0.06, T ")]"]) mathSize)]]

def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end RemainderTerms

/-- The three signed windows behind `totalRemainder_eq`, with the two cancellations. -/
def remainderTerms : Scene where
  id := "remainder-terms"
  height := RemainderTerms.canvasHeight
  title := "Why three remainder terms survive"
  desc := "Summing the order-a prime sums over the a-places and dividing by a gives three signed " ++
    "windows, each with a remainder and a main term. Here A is the number of a-places, B the " ++
    "number of b-places, q = q₀ and φ = φ(q). The first window, all n with coefficient plus A at " ++
    "cut-off x₁, gives the remainder plus A times R sub 1 of x₁ and the main term plus A times the " ++
    "quantity log x₁ plus c sub 1. The second, class 1 modulo q with coefficient plus B at cut-off " ++
    "x, gives plus B times R sub q of x and plus B times the quantity log x over φ plus c sub q. " ++
    "The third, class 1 with coefficient minus B at cut-off x₁, gives minus B times R sub q of x₁ " ++
    "and minus B times the quantity log x₁ over φ plus c sub q. The terms plus B c sub q and minus " ++
    "B c sub q cancel, while A c sub 1 remains. The main-term column sums to A times mainPrimeSum " ++
    "over a, which is A times the quantity log x₁ plus c sub 1, plus B times the quantity log x " ++
    "minus log x₁, over φ. Subtracting this column and restoring the factor a gives totalRemainder " ++
    "equal to a times the quantity A R sub 1 of x₁ plus B times the difference R sub q of x minus " ++
    "R sub q of x₁. The signs are those of the coefficients, not of the remainders."
  caption := "The order-a prime sums over the a-places, divided by a. Every a-place contributes the " ++
    "unrestricted window at x₁. For n ≡ 1 mod q₀, the place count gives B changes of weight from " ++
    "a/x₁ to a/x, one for each b-place. These add B times the class-1 window at x and subtract B " ++
    "times the class-1 window at x₁. " ++
    "Here A and B are the numbers of a-places and b-places, q = q₀ and φ = φ(q). The two class-1 " ++
    "constants cancel and A c₁ remains. Subtracting A times the expected value, divided by a, " ++
    "removes the main-term column, and a times the remaining column is the total remainder. The " ++
    "signs are those of the coefficients; nothing is claimed about the sign of R."
  body := #[RemainderTerms.composed.translate 320
    (-(RemainderTerms.margin + Compose.ext RemainderTerms.composed Illuminate.Vec2.north))]

end GRHBlueprint.Diagrams
