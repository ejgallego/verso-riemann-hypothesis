import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

namespace ColengthFamily

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 18
/-- Width of the panels. -/
private def column : Float := 604
private def padX : Float := 20
private def inner : Float := column - 2 * padX
/-- Labels with a script or a matrix are set at 28, so every run stays at least 12 px on a 390 px
screen. -/
private def mathSize : Nat := 28
private def st : Style := {}
private def T (s : String) : Box := Box.text st s
/-- An integer entry, with a true minus sign. -/
private def entry (n : Int) : Box := T (if n < 0 then "−" ++ toString n.natAbs else toString n)
private def mat (rows : List (List Int)) : Box := matrix st (rows.map (·.map entry))
/-- `mat`, with the first row painted amber. -/
private def matFirstRow (rows : List (List Int)) (color : Color) : Box :=
  matrix st (rows.mapIdx fun i r => r.map fun n => if i == 0 then (entry n).paint color else entry n)

private def I : List (List Int) := [[1, 0], [0, 1]]
private def U : List (List Int) := [[2, 1], [0, 1]]
private def V : List (List Int) := [[1, -1], [0, 4]]

/-- The product of two 2 × 2 integer matrices. -/
private def mul (a b : List (List Int)) : List (List Int) :=
  a.map fun r => (List.range 2).map fun j => (List.range 2).foldl (fun s k => s + r.getD k 0 * (b.getD k []).getD j 0) 0

/-- One stage of the family: its rows as a matrix, with the module they lie in underneath. -/
private def stage (name : Lean.Name) (rows : List (List Int)) (module : String) : Picture :=
  vsep 10 [namedWithAnchors name (math (mat rows) mathSize), label s!"rows in {module}" 23 muted]

/-- `d` with its envelope's vertical centre on the origin. -/
private def centred (d : Picture) : Picture :=
  d.translate 0 (-(ext d Vec2.north - ext d Vec2.south) / 2)

/-- `d` with an arrow from the matrix `src` to the matrix `tgt`, its name above and its
determinant below. -/
private def step (d : Picture) (src tgt : Lean.Name) (name : String) (det : Nat) : Picture :=
  let p := anchorAt d (src ++ `east)
  let q := anchorAt d (tgt ++ `west)
  let mid := 0.5 * (p + q)
  group #[arrowBetween d (src ++ `east) (tgt ++ `west) blue 3 12,
    placeAt mid.x (-mid.y - 24) (centred (math (T name) mathSize blue)),
    placeAt mid.x (-mid.y + 26) (centred (label s!"det {name} = {det}" 22 blue 600))]

/-- The two changes of family and the shortcut by their product. -/
private def chain : Picture :=
  let stages :=
    hsep 132 [stage `m₀ I "M", stage `m₁ (mul U I) "N", stage `m₂ (mul V (mul U I)) "P"]
  let d := step (step stages `m₀ `m₁ "U" 2) `m₁ `m₂ "V" 4
  let a := anchorAt d `m₀.south
  let b := anchorAt d `m₂.south
  let floor := -ext stages Vec2.south
  let level := floor - 30
  let shortcut := math (hbox [T "VU = diag(2, 4),", space 0.6, T "det(VU) = 8"]) mathSize teal
  let d := Diagram.compose d (group #[
    line a.x (-(floor - 6)) a.x (-level) teal 3, line a.x (-level) b.x (-level) teal 3,
    arrow b.x (-level) b.x (-(floor - 6)) teal 3])
  vsep 14 [d, shortcut]

def composed : Picture :=
  let card := fun (fill border : Color) (rows : List (Align × Picture)) =>
    panel fill rows (border := border) (w := some column) (padX := padX) (padY := 16) (spacing := 14)
  vsep 0 [
    label "Same determinant, wrong family" 31 ink 700, gap 12,
    label "Rows of one ordered family over the 2-adic integers" 23 muted, gap 14,
    -- Leave room for the right overhang of the calligraphic capital before the exponent.
    math (hbox [T "M =", wordSpace st, sup st (hbox [T "𝒪", kern 0.16]) (T "2"), T ",",
      space 0.6, T "N = 2𝒪 × 𝒪,", space 0.6,
      T "P = 2𝒪 × 4𝒪"]) mathSize, gap 20,
    card blueTint blue [(.left 0, label "Change the family twice" 24 blue 700), (.center, chain)],
    gap 16,
    hsep 48 [math (hbox [T "U =", wordSpace st, mat U]) mathSize blue,
      math (hbox [T "V =", wordSpace st, mat V]) mathSize blue],
    gap 18,
    card amberTint amber [(.left 0, label "The other order: same determinant" 24 amber 700),
      (.left 0, math (hbox [T "UV =", wordSpace st, matFirstRow (mul U V) amber, T ",", space 0.6, T "det(UV) = 8"])
        mathSize),
      (.left 0, math (T "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪") mathSize amber)]]

def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end ColengthFamily

/-- A worked family for `ColengthDvd.trans`: the product of the two changes in the right order. -/
def colengthFamily : Scene where
  id := "colength-family"
  height := ColengthFamily.canvasHeight
  title := "Same determinant, wrong family"
  desc := "Over the 2-adic integers 𝒪, let M = 𝒪², N = 2𝒪 × 𝒪 and P = 2𝒪 × 4𝒪. The two " ++
    "coordinate vectors, the rows of the identity matrix, lie in M. The first change U has rows " ++
    "(2, 1) and (0, 1) and determinant 2. Applied to the coordinate vectors it gives the rows " ++
    "(2, 1) and (0, 1), which lie in N. The second change V has rows (1, −1) and (0, 4) and " ++
    "determinant 4. Applied to these rows it subtracts the second row from the first and " ++
    "multiplies the second by 4, giving the rows (2, 0) and (0, 4), which lie in P. A shortcut " ++
    "arrow labels the composite VU = diag(2, 4), with determinant 8. In the other order, UV has " ++
    "rows (2, 2) and (0, 4) and also determinant 8, but its first row (2, 2) is not in P because " ++
    "4 does not divide 2 in 𝒪. The matrices concern this one family only."
  caption := "One family over the 2-adic integers 𝒪, with M = 𝒪², N = 2𝒪 × 𝒪 and P = 2𝒪 × 4𝒪. " ++
    "U carries the coordinate family into N and V carries the resulting family into P, so the " ++
    "composite change of family is VU = diag(2, 4), whose determinant 8 divides 2 · 4. The product UV in the " ++
    "other order has the same determinant, but its row (2, 2) is not in P since 4 ∤ 2 in 𝒪. The " ++
    "product follows the order of the two changes, and the rows must be checked as well as the " ++
    "determinant. The colength conditions quantify over every finite family; these matrices treat " ++
    "one family only."
  body := #[ColengthFamily.composed.translate 320
    (-(ColengthFamily.margin + Compose.ext ColengthFamily.composed Illuminate.Vec2.north))]

end GRHBlueprint.Diagrams
