import GRHBlueprint.Diagrams.Drawing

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
    "The open strip lies between the dashed vertical boundaries at real parts zero and one. " ++
    "The blue shading marks the right half-plane beyond real part one half. A hypothetical zero " ++
    "s for chi above the real axis is joined to one minus s for inverse chi below the axis. " ++
    "The principal-character pole is at one on the real axis. The negative even trivial zeros " ++
    "of zeta are plotted on a separate real-axis inset, at minus six, minus four and minus two, " ++
    "with an ordinary tick at zero and the pattern continuing left."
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

/-- Compare the two bounds vertically to keep the arithmetic legible on a narrow page. -/
def cancellation : Scene where
  id := "cancellation"
  height := 712
  title := "Cancellation of the main amount"
  desc :=
    "Theorem C gives a normalized lower bound M minus 3S. The same family's logarithmic squared " ++
    "covolume plus twice its logarithmic index, divided by target dimension, is at most M minus " ++
    "n over target dimension times mR plus S plus 2I. Cancelling M bounds the signed remainder " ++
    "contribution by 4S plus 2I. The three rows give the allowances for A(a), A(b) together with " ++
    "B, and C."
  caption :=
    "Here T is the complex target space, M is the main amount and R is the signed total remainder. " ++
    "The two bounds use the same n independent forms. Since n ≤ dim T and M + S ≥ 0, the " ++
    "upper bound enlarges (n / dim T)(M + S) to M + S and keeps the factor on −mR."
  body := #[
    text 24 31 "Cancel the common main amount" 32 ink 700,
    rect 24 63 592 100 tealTint,
    text 44 89 "Lower bound · Theorem C" 24 teal 700,
    coloredText 320 135 32 [("M", teal), (" − 3S", ink)],
    text 320 182 "≤" 29 muted 700 "middle",
    rect 24 202 592 62 blueTint,
    text 320 233 "(V + 2δ) / dim T" 33 blue 700 "middle",
    text 320 284 "≤" 29 muted 700 "middle",
    rect 24 304 592 101 tealTint,
    text 44 330 "Upper bound · Theorems A and B" 24 teal 700,
    coloredText 320 378 31 [("M", teal), (" − (n / dim T)mR", amber), (" + S + 2I", ink)],
    rect 24 427 592 100 amberTint,
    text 44 452 "After cancelling M" 24 amber 700,
    text 320 500 "(n / dim T)mR ≤ 4S + 2I" 32 amber 700 "middle",
    rect 24 547 592 149 blueTint,
    text 44 573 "A(a)" 24 blue 700,
    text 183 573 "S = f a (log b)⁴" 25 ink,
    line 44 596 596 596 white 2,
    text 44 620 "A(b) + B" 24 blue 700,
    text 183 620 "2I = 20 log(1 + 2b²) f a (log b)³" 25 ink,
    line 44 644 596 644 white 2,
    text 44 669 "C" 24 blue 700,
    text 183 669 "3S = 3 f a (log b)⁴" 25 ink]

end GRHBlueprint.Diagrams
