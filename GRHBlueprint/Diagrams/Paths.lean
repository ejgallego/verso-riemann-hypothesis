import GRHBlueprint.Diagrams.Compose

namespace GRHBlueprint.Diagrams

open Drawing

namespace Seesaw

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 16
/-- Width of the two chains and of the result panel. -/
private def column : Float := 560
/-- Arrows stop this far short of a node. -/
private def inset : Float := 6
private def st : Style := {}

/-- A chain node: `base` with a real subscript `index`, on a tinted box. -/
private def node (name : Lean.Name) (base index : String) (fill accent : Color) : Picture :=
  namedWithAnchors name <| group #[rect (-43) (-31) 86 62 fill accent,
    math (sub st (Box.text st base) (Box.text st index)) 31 accent]

/-- The elided middle of a chain, with room on each side for the arrows' clearance. Its envelope is
symmetric about the chain's centre line, so the arrows to and from it stay level. -/
private def dots (name : Lean.Name) : Picture :=
  let d := label "⋯" 33 muted 700
  let (w, h) := (Diagram.width d / 2 + 6, Diagram.height d / 2)
  namedWithAnchors name <| withEnvelope (Envelope.ofBounds ⟨-w, -h⟩ ⟨w, h⟩) d

/-- A chain of four stops spread evenly across the column. -/
private def chain (stops : List Picture) : Picture :=
  let widths := stops.foldl (fun w d => w + Diagram.width d) 0
  hsep ((column - widths) / (stops.length - 1).toFloat) stops

/-- The two chains with their titles and the result. Every arrow joins named anchors. -/
def composed : Picture :=
  let col := vsep 0 [
    label "Upper chain (composite lift)" 27 blue 700, gap 18,
    chain [node `x0 "X" "0" blueTint blue, node `x1 "X" "1" blueTint blue, dots `xDots,
      node `xm "X" "m" blueTint blue], gap 88,
    chain [node `y0 "Y" "0" tealTint teal, node `y1 "Y" "1" tealTint teal, dots `yDots,
      node `ym "Y" "m" tealTint teal], gap 16,
    label "Lower chain" 27 teal 700, gap 16,
    panel blueTint [(.center, label "Lower result = c · upper result, c ≠ 0" 25 ink 600)]
      (w := some column) (padY := 11)]
  let col := [(`x0, `x1), (`x1, `xDots), (`xDots, `xm)].foldl (init := col) fun col (a, b) =>
    arrowBetween col (a ++ `east) (b ++ `west) blue (inset := inset)
  let col := [(`y0, `y1), (`y1, `yDots), (`yDots, `ym)].foldl (init := col) fun col (a, b) =>
    arrowBetween col (a ++ `east) (b ++ `west) teal (inset := inset)
  let col := arrowBetween col `x0.south `y0.north teal (inset := inset)
  let col := arrowBetween col `xm.south `ym.north blue (inset := inset)
  -- Each vertical arrow's name sits beside its midpoint, on the inner side.
  let mid (a b : Lean.Name) : Vec2 := 0.5 * (anchorAt col a + anchorAt col b)
  let p := mid `x0.south `y0.north
  let q := mid `xm.south `ym.north
  Diagram.compose col (group #[rightOf p.x (-p.y) 15 (label "Poincaré map" 23 teal 600),
    leftOf q.x (-q.y) 15 (label "Restriction" 23 blue 600)])

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Seesaw

/-- The two paths on forms in the seesaw identity. -/
def seesaw : Scene where
  id := "seesaw"
  height := Seesaw.canvasHeight
  title := "Two routes from X₀ to Yₘ"
  desc :=
    "The upper chain, or composite lift, runs right from X₀ via X₁ to Xₘ " ++
    "and then down by restriction to Yₘ. The lower route applies the Poincaré map from X₀ " ++
    "down to Y₀, then follows the lower chain right via Y₁ to Yₘ. For fixed Poincaré data, " ++
    "the lower result is c times the upper result, with the same nonzero c for every twist " ++
    "and ramified source form."
  caption :=
    "Upper and lower label the two chains in the diagram. The upper chain uses a " ++
    "twist-dependent finite combination of translated kernel data and ends by restriction. " ++
    "For fixed Poincaré data, the lower result equals a single nonzero scalar c times " ++
    "the upper result for every twist and ramified source form."
  body := #[Seesaw.composed.translate 320
    (-(Seesaw.margin + Compose.ext Seesaw.composed Illuminate.Vec2.north))]

private def turnTint : Illuminate.Color := .rgb 237 225 248

namespace Exchange

open Illuminate Illuminate.Diagram Compose MathBox Box

private def margin : Float := 20
/-- Width of the text column; headings start at its left edge. -/
private def column : Float := 544
/-- Side of a cell in the schematic grid, and of the enlarged square. -/
private def cell : Float := 88
private def square : Float := 176
/-- Gap between a corner and its label. -/
private def gap : Float := 20

/-- A point in a block's own coordinates, y down as in `Drawing`. -/
private abbrev P := Float × Float

private def seg (a b : P) (color : Color) (width : Float) (dash : StrokeDash := .solid) : Picture :=
  line a.1 a.2 b.1 b.2 color width dash

/-- An arrow of length `len` centred on the segment from `a` to `b`, pointing from `a` to `b`. -/
private def midArrow (a b : P) (color : Color) (width : Float) (len : Float := 70) : Picture :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let d := (dx * dx + dy * dy).sqrt
  let (ux, uy) := (dx / d * len / 2, dy / d * len / 2)
  let (mx, my) := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  arrow (mx - ux) (my - uy) (mx + ux) (my + uy) color width

/-- A polyline through `pts`. -/
private def path (pts : List P) (color : Color) (width : Float) (dash : StrokeDash := .solid) :
    Array Picture :=
  (pts.zip pts.tail).toArray.map fun (a, b) => seg a b color width dash

/-- Two labels stacked and centred on height `y`. -/
private def stack (a b : Picture) : Picture := vsep 6 [a, b]

/-- A heading and its subtitle, set from the column's left edge. -/
private def heading (title subtitle : String) : Picture :=
  vsep 12 [row column (.left 0) (label title 28 ink 700),
    row column (.left 0) (label subtitle 22 muted)]

/-- Grid point `(i, j)` of the schematic 4 × 4 grid, centred on the origin: `i` runs right and
`j` up, so `(m, 0)` is the lower right corner. -/
private def g (i j : Float) : P := ((i - 2) * cell, (2 - j) * cell)

/-- The schematic grid with the first, last and intermediate paths and their corner labels. -/
private def grid : Picture :=
  let lo := g 0 0
  let hi := g 4 4
  let half (corner : P) (fill : Color) : Picture :=
    let triangle := PathData.empty |>.moveTo ⟨lo.1, -lo.2⟩ |>.lineTo ⟨corner.1, -corner.2⟩
      |>.lineTo ⟨hi.1, -hi.2⟩ |>.close
    Diagram.fromPath triangle fill { color := .transparent }
  let ticks := (List.range 5).toArray.map (·.toFloat)
  let lines := ticks.map (fun k => seg (g k 0) (g k 4) outline 1) ++
    ticks.map (fun k => seg (g 0 k) (g 4 k) outline 1)
  -- The intermediate path meets the diagonal at (2,2), then goes via (1,2) to (1,3).
  let intermediate := [g 4 0, g 3 0, g 3 1, g 2 1, g 2 2, g 1 2, g 1 3, g 0 3, g 0 4]
  let (tx, ty) := g 1 3
  let corner (s : String) (color : Color) := label s 23 color 600
  let named (name coord : String) := stack (label name 22 ink 700) (label coord 22 muted)
  span column <| group (#[half (g 0 4) blueTint, half (g 4 0) tealTint,
      rect tx ty cell cell turnTint .transparent 0] ++ lines ++
    #[seg lo (g 4 4) blue 2 .dotted] ++
    path [g 4 0, lo, g 0 4] teal 5 ++ path [g 4 0, hi, g 0 4] amber 5 ++
    #[midArrow (g 4 0) lo teal 5, midArrow lo (g 0 4) teal 5,
      midArrow (g 4 0) hi amber 5, midArrow hi (g 0 4) amber 5] ++
    path intermediate muted 3 .dashed ++
    #[circle (g 0 4).1 (g 0 4).2 9 ink, circle (g 4 0).1 (g 4 0).2 9 ink,
      circle (g 1 2).1 (g 1 2).2 7 white muted,
      leftOf (g 0 4).1 (g 0 4).2 gap (named "End" "(0,m)"),
      rightOf (g 4 0).1 (g 4 0).2 gap (named "Start" "(m,0)"),
      leftOf lo.1 lo.2 gap (corner "(0,0)" teal),
      rightOf hi.1 hi.2 gap (corner "(m,m)" amber),
      placeAt (g 0.5 3.5).1 (g 0.5 3.5).2 (label "Y grid" 23 blue 600),
      placeAt (g 3.5 0.5).1 (g 3.5 0.5).2 (label "Ỹ grid" 23 teal 600)])

/-- A legend entry: a sample stroke or swatch, then its label. -/
private def key (sample : Picture) (s : String) (color : Color) (sep : Float := 13) : Picture :=
  hsep sep [sample, label s 24 color 600]

private def stroke (color : Color) (width : Float) (dash : StrokeDash := .solid) : Picture :=
  line 0 0 36 0 color width dash

/-- The four keys in two columns, each column as wide as its widest key. -/
private def legend : Picture :=
  let cols := [[key (stroke teal 5) "First path" teal, key (stroke muted 3 .dashed) "Intermediate path" muted],
    [key (stroke amber 5) "Last path" amber, key (rect 0 0 36 20 turnTint outline 3) "Turn square" ink]]
  let widths := cols.map fun c => c.foldl (fun m d => max m (Diagram.width d)) 0
  let rows := [0, 1].map fun r => hsep 48 ((cols.zip widths).map fun (c, w) => row w (.left 0) c[r]!)
  vsep 14 rows

private def st : Style := {}

/-- `m² turns · one per square`, with a raised 2. -/
private def turns : Box :=
  hbox [sup st (Box.text st "m") (Box.text st "2"), wordSpace st, Box.text st "turns · one per square"]

/-- One turn in the enlarged square: before (dashed, left then up via `(i,j)`) and after (blue,
up then left via `(i+1,j+1)`). -/
private def turn : Picture :=
  let h := square / 2
  let (nw, ne, sw, se) : P × P × P × P := ((-h, -h), (h, -h), (-h, h), (h, h))
  let tag (s : String) (color : Color) (weight : Nat) := label s 24 color weight
  span column <| group (#[rect (-h) (-h) square square turnTint .transparent 0] ++
    path [se, sw, nw] muted 4 .dashed ++ path [se, ne, nw] blue 5 ++
    #[midArrow se sw muted 4 63, midArrow sw nw muted 4 63,
      midArrow se ne blue 5 63, midArrow ne nw blue 5 63,
      circle nw.1 nw.2 8 ink, circle se.1 se.2 8 ink,
      circle sw.1 sw.2 7 white muted, circle ne.1 ne.2 7 white blue,
      leftOf nw.1 nw.2 gap (tag "(i,j+1)" ink 400),
      rightOf ne.1 ne.2 gap (tag "(i+1,j+1)" blue 600),
      leftOf (-h) 0 gap (tag "Before" muted 700),
      rightOf h 0 gap (tag "After" blue 700),
      leftOf sw.1 sw.2 gap (tag "(i,j)" muted 600),
      rightOf se.1 se.2 gap (tag "(i+1,j)" ink 400)])

/-- The dot key under the enlarged square. -/
private def dots : Picture :=
  hsep 44 [key (circle 0 0 8 ink) "Fixed ends" ink 17, key (circle 0 0 8 white muted) "Corner that flips" ink 17]

/-- The figure as one column centred on the origin. -/
def composed : Picture :=
  vsep 0 [
    heading "From first path to last path" "Schematic 4 × 4 grid",
    Compose.gap 26, grid, Compose.gap 30, legend, Compose.gap 22,
    panel blueTint [(.center, math turns 28)] (padX := 24) (padY := 10),
    Compose.gap 22, hrule column, Compose.gap 22,
    heading "One square turn" "The highlighted square, enlarged",
    Compose.gap 34, turn, Compose.gap 32, dots]

/-- Canvas height, from the composed extent. -/
def canvasHeight : Nat := (Diagram.height composed + 2 * margin).ceil.toUInt64.toNat

end Exchange

/-- The first and last paths, with an intermediate path through the enlarged square. -/
def exchange : Scene where
  id := "exchange"
  height := Exchange.canvasHeight
  title := "The first and last paths and a square turn"
  desc :=
    "The four-by-four grid is schematic. Paths go left or up from (m,0) at bottom right " ++
    "to (0,m) at top left. The first path goes through (0,0), and the last goes through " ++
    "(m,m). The diagonal separates the Ỹ grid on the lower-right from the Y grid on the " ++
    "upper-left. The dashed intermediate path goes through (2,2), (1,2), and (1,3) on the " ++
    "boundary of the tinted turn square. The inset shows the switch from left then up via " ++
    "(i,j) to up then left via (i+1,j+1). Filled dots mark fixed endpoints, and open dots " ++
    "mark the exchanged corners. The first and last paths enclose m squared unit squares, " ++
    "and the transfer uses one turn per square."
  caption :=
    "A path moves left or up and passes from the Ỹ grid into the Y grid at the diagonal. " ++
    "The inset shows a turn on the dashed intermediate path. Each turn adds one square " ++
    "to the region swept from the first path, so the full period transfer takes m² turns."
  body := #[Exchange.composed.translate 320
    (-(Exchange.margin + Compose.ext Exchange.composed Illuminate.Vec2.north))]

end GRHBlueprint.Diagrams
