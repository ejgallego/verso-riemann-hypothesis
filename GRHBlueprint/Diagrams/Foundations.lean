import GRHBlueprint.Diagrams.Drawing

namespace GRHBlueprint.Diagrams

open Drawing

/-- A top-down reading map. Arrows run from a supporting step toward its conclusion. -/
def spine : Scene where
  id := "spine"
  height := 680
  title := "The proof at a glance"
  desc :=
    "Reading down, five public results in chapter 1 follow from half-plane nonvanishing and " ++
    "its criterion in chapter 2. The one-sided bound, also in chapter 2, supplies the estimate " ++
    "required by the criterion. It comes from the main inequality in chapter 3, which uses " ++
    "three branches. " ++
    "Theorem A(a) controls size in chapters 4 and 5. Theorem B provides spanning in chapters " ++
    "4 and 6, and Theorem A(b) controls the index in chapters 4 and 12. Theorem C gives the " ++
    "determinant lower bound in chapters 7 and 8. Chapters 9 to 13 give the data, prime sums, " ++
    "analysis, and lattices behind these steps. Arrows lead from inputs toward conclusions."
  caption :=
    "Read from the public conclusions down through the steps they use. The three pillars " ++
    "meet at the main inequality. Arrows point from each input to the step it supports."
  body := #[
    text 320 34 "The proof at a glance" 32 ink 700 "middle",
    rect 32 64 576 55 tealTint teal,
    text 286 91 "5 public results" 28 teal 700 "middle",
    text 580 91 "Ch. 1" 22 teal 600 "end",
    arrow 320 144 320 122 teal 3,
    rect 32 147 576 55 blueTint blue,
    text 282 174 "Zero-free half-plane and criterion" 26 blue 700 "middle",
    text 580 174 "Ch. 2" 22 blue 600 "end",
    arrow 320 227 320 205 blue 3,
    rect 32 230 576 55 blueTint blue,
    text 286 257 "One-sided bound" 27 blue 700 "middle",
    text 580 257 "Ch. 2" 22 blue 600 "end",
    arrow 320 310 320 288 blue 3,
    rect 32 313 576 55 tealTint teal,
    text 286 340 "Main inequality" 28 teal 700 "middle",
    text 580 340 "Ch. 3" 22 teal 600 "end",
    arrow 320 394 320 371 teal 3,
    line 114 394 526 394 teal 2,
    line 114 394 114 413 teal 2,
    line 320 394 320 413 teal 2,
    line 526 394 526 413 teal 2,
    rect 24 416 180 150 blueTint blue,
    text 114 440 "Theorem A(a)" 23 blue 700 "middle",
    text 114 476 "Upper size" 24 ink 600 "middle",
    text 114 544 "Ch. 4–5" 22 muted 400 "middle",
    rect 212 416 216 150 blueTint blue,
    text 320 440 "Theorems B + A(b)" 22 blue 700 "middle",
    text 320 476 "Span and index" 23 ink 600 "middle",
    text 320 544 "Ch. 4, 6, 12" 22 muted 400 "middle",
    rect 436 416 180 150 blueTint blue,
    text 526 440 "Theorem C" 24 blue 700 "middle",
    text 526 476 "Determinant" 22 ink 600 "middle",
    text 526 510 "lower bound" 22 ink 600 "middle",
    text 526 544 "Ch. 7–8" 22 muted 400 "middle",
    arrow 114 593 114 569 muted 2,
    arrow 320 593 320 569 muted 2,
    arrow 526 593 526 569 muted 2,
    line 114 593 526 593 muted 2,
    line 320 593 320 613 muted 2,
    rect 32 616 576 51 tealTint teal,
    text 320 641 "Foundations · Ch. 9–13" 27 teal 700 "middle"]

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
    "sums at the a-places, the derivative order is a equal to x times b. A weight choice of b " ++
    "gives the cut-off x, and a weight of a over x one gives the cut-off x one."
  caption :=
    "The a-places and b-places are disjoint. In the order-a prime sum at an a-place, the weight " ++
    "is evaluated at the translated place in each term. The positive part with weight b vanishes " ++
    "beyond x. With weight a/x₁ it vanishes beyond x₁."
  body := #[
    text 320 35 "Two place sets, two weight values" 31 ink 700 "middle",
    text 320 75 "Infinite places of E as units modulo q₁" 24 muted 400 "middle",
    rect 31 102 578 91 tealTint teal,
    text 53 130 "a-places" 29 teal 700,
    text 53 168 "τ ≡ 1 mod q₀" 23 teal,
    text 582 139 "Weight a/x₁" 26 teal 700 "end",
    rect 31 213 578 155 blueTint blue,
    text 52 240 "Class −1" 26 blue 700,
    text 582 240 "τ ≡ −1 mod q₀" 23 blue 400 "end",
    rect 49 266 260 87 amberTint amber,
    text 179 290 "b-places (sparse)" 25 amber 700 "middle",
    text 179 328 "b = a/x" 26 amber 700 "middle",
    rect 331 266 260 87 white outline,
    text 461 290 "Remaining in class −1" 22 ink 600 "middle",
    text 461 328 "Weight a/x₁" 25 ink 400 "middle",
    rect 31 389 578 63 blueTint outline,
    text 53 420 "Other residue classes" 24 blue 600,
    text 582 420 "Weight a/x₁" 25 ink 400 "end",
    line 31 477 609 477 outline 2,
    text 320 505 "Prime sums at a-places" 25 teal 700 "middle",
    text 320 545 "Long order a = xb" 27 ink 700 "middle",
    text 165 587 "Weight b → cut-off x" 23 amber 600 "middle",
    text 470 587 "Weight a/x₁ → cut-off x₁" 22 teal 600 "middle"]

/-- The selected translated images span all but a small part of the target. -/
def spanning : Scene where
  id := "spanning"
  height := 514
  title := "Few translates span most of the target"
  desc :=
    "Three schematic examples of selected normalized Poincaré images are shown as overlapping " ++
    "bars. The second-moment estimate is used to select the translates. Their combined linear " ++
    "span, shown below, has dimension n in a target of dimension d sub T. Its dimension is at " ++
    "least the product of d sub T and one minus four over b squared. The missing dimension is at " ++
    "most four times d sub T over b squared. At the chosen scale the span has at least half the " ++
    "target dimension. The drawn gap is enlarged for readability."
  caption :=
    "The spreading estimate lets the greedy construction add translates that reduce the " ++
    "missing dimension for the full source. Restricting to the ramified source accounts for " ++
    "the remaining loss. The bands may overlap, and the resulting gap is enlarged for readability."
  body := #[
    text 320 35 "Few translates span most of the target" 29 ink 700 "middle",
    rect 34 70 572 140 blueTint blue,
    text 320 94 "Selected normalized images" 26 blue 700 "middle",
    rect 72 119 289 15 tealTint teal 7,
    rect 203 151 298 15 white blue 7,
    rect 131 181 327 15 tealTint teal 7,
    arrow 320 214 320 253 blue 3,
    formula 320 279 28 ["Target dimension d", subscript "T"] blue,
    rect 42 307 556 62 white outline 0,
    rect 43 308 431 60 blueTint .transparent 0,
    rect 474 308 123 60 amberTint .transparent 0,
    line 474 308 474 368 amber 2,
    text 254 338 "Combined span" 28 blue 700 "middle",
    text 535 338 "Gap" 27 amber 700 "middle",
    formula 320 399 29 ["n ≥ (1 − 4/b²)d", subscript "T"] blue,
    formula 320 443 28 ["d", subscript "T", " − n ≤ 4d", subscript "T", "/b²"] amber,
    formula 320 484 28 ["In particular, n ≥ d", subscript "T", "/2"] ink]

/-- At each prime and isomorphism pair one matrix works for every allowed twist. -/
def twists : Scene where
  id := "twists"
  height := 720
  title := "One matrix for every allowed twist"
  desc :=
    "Fix a pair iota over a prime ell and a finite family y. Choose one square matrix u over " ++
    "the valuation ring on the complex field given by iota. Its row combinations are z sub i, " ++
    "the sum over k of u sub i k times y sub k. The valuation at iota of its determinant is " ++
    "at most e of ell. For every twist allowed at ell, the twisted lift of each z sub i is " ++
    "integral at iota. The two pictured branches stand for arbitrary allowed twists. The matrix " ++
    "may vary with iota, while the nonnegative loss e of ell depends only on the prime. Over " ++
    "every finite set U of primes, the sum of e of ell times log ell is at most delta."
  caption :=
    "The same matrix serves every allowed twist at the fixed pair. Its coefficients are in the " ++
    "valuation ring on ℂ induced by ι, and the matrix may change with ι. For the target lattice, an " ++
    "allowed twist has modulus norm prime to ℓ. The global logarithmic index bound is δ."
  body := #[
    text 320 34 "One matrix for every allowed twist" 31 ink 700 "middle",
    rect 53 69 534 81 blueTint blue,
    text 320 94 "Fix a pair ι ∣ ℓ" 27 blue 700 "middle",
    text 320 129 "and a finite family y" 22 ink 400 "middle",
    arrow 320 155 320 176 blue 3,
    rect 53 182 534 146 tealTint teal,
    formula 320 211 28 ["One matrix u over 𝒪", subscript "ι"] teal,
    formula 320 254 30 ["z", subscript "i", " = ∑", subscript "k", " u", subscript "ik",
      " y", subscript "k"] ink,
    formula 320 298 28 ["val", subscript "ι", "(det u) ≤ e(ℓ)"] ink,
    arrow 320 334 320 362 teal 3,
    rect 53 369 534 53 blueTint blue,
    text 320 395 "Every twist allowed at ℓ" 27 blue 700 "middle",
    line 320 423 320 446 blue 2,
    line 176 446 464 446 blue 2,
    arrow 176 446 176 470 blue 3,
    arrow 464 446 464 470 blue 3,
    rect 53 477 246 100 tealTint teal,
    formula 176 505 29 ["Θ", subscript "ξ", " z", subscript "i"] teal,
    text 176 547 "Integral at ι" 24 teal 600 "middle",
    rect 341 477 246 100 tealTint teal,
    formula 464 505 29 ["Θ", subscript "ξ′", " z", subscript "i"] teal,
    text 464 547 "Integral at ι" 24 teal 600 "middle",
    rect 53 601 534 92 amberTint amber,
    text 320 625 "For every finite prime set U" 23 amber 700 "middle",
    formula 320 664 29 ["∑", subscript "ℓ∈U", " e(ℓ) log ℓ ≤ δ"] ink]

end GRHBlueprint.Diagrams
