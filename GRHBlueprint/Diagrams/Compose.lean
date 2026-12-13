import GRHBlueprint.Diagrams.Drawing
import GRHBlueprint.Diagrams.MathBox

/-! # Figure layout on measured envelopes

Glue between the drawing helpers and Illuminate's composition (`vsep`, `withEnvelope`,
`namedWithAnchors`, `connectU`). Every label gets an envelope from the `FigureFont` advances and
the face's `GlyphBounds` instead of Illuminate's per-class width estimate. Panels, rules and
connectors are then sized from what will actually be drawn. Nothing here changes Illuminate. -/

namespace GRHBlueprint.Diagrams.Compose

open Illuminate Illuminate.Diagram Drawing

/-- Height of the `central` baseline above the alphabetic one, in em. Illuminate centres text on it. -/
def central : Float := (FigureFont.ascent - FigureFont.descent) / 2

/-- Cap height and descender of the face. Every row is at least this tall, so a row without
descenders keeps the same rhythm as one with them. -/
def strut (bold : Bool) : Float × Float :=
  ((GlyphBounds.ink bold "g").1, (GlyphBounds.ink bold "H").2)

/-- Ink extent of a run in em, y up from its baseline, widened to the strut. -/
def inkV (bold : Bool) (s : String) : Float × Float :=
  let (lo, hi) := GlyphBounds.ink bold s
  let (sl, sh) := strut bold
  (min lo sl, max hi sh)

/-- Envelope of a run centred horizontally on the origin and vertically on the central baseline. -/
def runEnv (w lo hi size : Float) : Envelope :=
  Envelope.ofBounds ⟨-w / 2, (lo - central) * size⟩ ⟨w / 2, (hi - central) * size⟩

/-- A centred text label with its true extent. -/
def label (s : String) (size : Nat) (color : Color := ink) (weight : Nat := 400) : Picture :=
  let bold := weight ≥ 600
  let fs := size.toFloat
  let (lo, hi) := inkV bold s
  withEnvelope (runEnv (FigureFont.width fs bold s) lo hi fs) (text 0 0 s size color weight "middle")

/-- Scale and baseline shift of a formula span, matching `Drawing.formula`'s tspans
(`baseline-shift` in em of the span's own 0.78em size). The formula's `dominant-baseline` is
`central`, so a smaller span is first aligned on its parent's central baseline, which lifts it by
`central * (1 - 0.78)` em before the shift. Chromium places scripts there (measured at 390 px). -/
private def spanGeometry : FormulaBaseline → Float × Float
  | .normal => (1, 0)
  | .subscript => (0.78, -0.24 * 0.78 + central * (1 - 0.78))
  | .superscript => (0.78, 0.44 * 0.78 + central * (1 - 0.78))

/-- Width and vertical ink (em of the formula size) of a bold formula. Formula runs keep their
spaces (`xml:space="preserve"`), so every space counts. -/
def formulaExtent (spans : List FormulaSpan) : Float × Float × Float :=
  spans.foldl (init := (0, (strut true).1, (strut true).2)) fun (w, lo, hi) span =>
    let (k, dy) := spanGeometry span.baseline
    let (a, b) := GlyphBounds.ink true span.label
    let drawn := span.label.any (!·.isWhitespace)
    (w + k * FigureFont.width 1 true span.label,
     if drawn then min lo (dy + k * a) else lo, if drawn then max hi (dy + k * b) else hi)

/-- A centred formula (`Drawing.formula`) with its true extent. -/
def mathLabel (size : Nat) (spans : List FormulaSpan) (color : Color := ink) : Picture :=
  let fs := size.toFloat
  let (w, lo, hi) := formulaExtent spans
  withEnvelope (runEnv (w * fs) lo hi fs) (formula 0 0 size spans color)

/-- A `MathBox` label centred like `label`: horizontally on the origin, with its central baseline
at 0. Its extent is the box's measured ink, widened to the strut. -/
def math (b : MathBox.Box) (size : Nat) (color : Color := ink) (st : MathBox.Style := {}) : Picture :=
  let fs := size.toFloat
  let (sl, sh) := strut st.bold
  withEnvelope (runEnv (b.width * fs) (min (-b.descent) sl) (max b.ascent sh) fs)
    (b.draw st 0 0 size color)

/-- Extent of `d` along a direction (0 if empty). -/
def ext (d : Picture) (v : Vec2) : Float :=
  match d.getEnvelope with
  | .empty => 0
  | .nonempty e => e v

inductive Align where
  | left (inset : Float)
  | center

/-- `d` unmoved, with its horizontal envelope exactly `[-w/2, w/2]`: for content already laid out
about the centre of a row of width `w`. -/
def span (w : Float) (d : Picture) : Picture :=
  withEnvelope (Envelope.ofBounds ⟨-w / 2, -ext d Vec2.south⟩ ⟨w / 2, ext d Vec2.north⟩) d

/-- Give `d` a row of width `w`: its horizontal envelope becomes exactly `[-w/2, w/2]`, with `d`
centred or set from the left edge. -/
def row (w : Float) (align : Align) (d : Picture) : Picture :=
  let placed := match align with
    | .center => d.translate (-(ext d Vec2.east - ext d Vec2.west) / 2) 0
    | .left inset => d.translate (-w / 2 + inset + ext d Vec2.west) 0
  withEnvelope (Envelope.ofBounds ⟨-w / 2, -ext d Vec2.south⟩ ⟨w / 2, ext d Vec2.north⟩) placed

/-- `d` with its origin moved to `(x, y)`, y down as in `Drawing`. -/
def placeAt (x y : Float) (d : Picture) : Picture := d.translate x (-y)

/-- `d` left of the point `(x, y)` (y down): its right edge `gap` short of `x`, its origin at `y`. -/
def leftOf (x y gap : Float) (d : Picture) : Picture := d.translate (x - gap - ext d Vec2.east) (-y)

/-- `d` right of the point `(x, y)` (y down): its left edge `gap` past `x`, its origin at `y`. -/
def rightOf (x y gap : Float) (d : Picture) : Picture := d.translate (x + gap + ext d Vec2.west) (-y)

/-- A vertical space. -/
def gap (h : Float) : Picture := Diagram.strut (Envelope.ofBounds ⟨0, -h / 2⟩ ⟨0, h / 2⟩)

/-- A horizontal rule across a row of width `w`. -/
def hrule (w : Float) (color : Color := outline) (thickness : Float := 1) : Picture :=
  row w .center (line (-w / 2) 0 (w / 2) 0 color thickness)

def stroke (color : Color) (width : Float := 2) : Stroke :=
  { color, width, lineCap := .round, lineJoin := .round }

/-- The natural width of a panel's content plus padding. -/
def panelWidth (rows : List (Align × Picture)) (padX : Float) : Float :=
  rows.foldl (init := 0) fun m (a, d) =>
    max m (Diagram.width d + 2 * padX + match a with | .left i => 2 * i | .center => 0)

/-- A panel sized from its content: `rows` stacked with `spacing`, padded, on a rounded rectangle
of width `w` (default: the natural width). -/
def panel (fill : Color) (rows : List (Align × Picture)) (border : Color := Color.transparent)
    (padX := 20.0) (padY := 18.0) (spacing := 14.0) (w : Option Float := none) : Picture :=
  let w := w.getD (panelWidth rows padX)
  let content := vsep spacing (rows.map fun (a, d) => row (w - 2 * padX) a d)
  let h := Diagram.height content + 2 * padY
  let centred := content.translate 0 (-(ext content Vec2.north - ext content Vec2.south) / 2)
  withEnvelope (Envelope.ofBounds ⟨-w / 2, -h / 2⟩ ⟨w / 2, h / 2⟩)
    (Diagram.atop centred (Diagram.roundedRect w h 12 fill (stroke border 2)))

/-- Where the named anchor `n` of `d` lies, y up. -/
def anchorAt (d : Picture) (n : Lean.Name) : Vec2 := (d.find n).origin.toVec2

/-- `d` with the figures' arrow (`Drawing.arrow`) from anchor `src` to anchor `tgt`, stopping
`inset` short of each end. -/
def arrowBetween (d : Picture) (src tgt : Lean.Name) (color : Color) (width : Float := 3)
    (inset : Float := 5) : Picture :=
  let p := anchorAt d src
  let q := anchorAt d tgt
  let u := (q - p).normalize
  let a : Vec2 := p + inset * u
  let b : Vec2 := q - inset * u
  Diagram.compose d (arrow a.x (-a.y) b.x (-b.y) color width)

/-- The bar height of `branch d src tgts`: between the source and the nearest target, a little
nearer the source so the arrows are the longer part. Targets may lie below or above the source. -/
def branchLevel (p : Vec2) (qs : List Vec2) (inset : Float := 5) : Float :=
  match qs with
  | [] => p.y
  | first :: rest =>
    let s : Float := if first.y ≤ p.y then 1 else -1
    let start := p.y - s * inset
    let stop := rest.foldl (fun m q => if s > 0 then max m q.y else min m q.y) first.y + s * inset
    (start + stop) / 2 + (start - stop) / 12

/-- `d` with a tree from anchor `src` to each anchor of `tgts`: a stem to the bar (`branchLevel`),
the bar across, and an arrow on to each target. The targets lie all below or all above `src`. -/
def branch (d : Picture) (src : Lean.Name) (tgts : List Lean.Name) (color : Color)
    (width : Float := 2) (head : Float := 3) (inset : Float := 5) : Picture :=
  match tgts.map (anchorAt d) with
  | [] => d
  | qs@(first :: _) =>
    let p := anchorAt d src
    let s : Float := if first.y ≤ p.y then 1 else -1
    let mid := branchLevel p qs inset
    let xs := p.x :: qs.map (·.x)
    let left := xs.foldl min p.x
    let right := xs.foldl max p.x
    let tree := group (#[line p.x (-(p.y - s * inset)) p.x (-mid) color width,
        line left (-mid) right (-mid) color width] ++
      (qs.map fun q => arrow q.x (-mid) q.x (-(q.y + s * inset)) color head).toArray)
    Diagram.compose d tree

/-- `d` with the anchors `srcs` joined into one arrow to the anchor `tgt` above them: a stem up from
each source to a bar, and an arrow from the bar to the target. The mirror image of `branch`. -/
def merge (d : Picture) (srcs : List Lean.Name) (tgt : Lean.Name) (color : Color)
    (width : Float := 2) (head : Float := 3) (inset : Float := 5) : Picture :=
  match srcs.map (anchorAt d) with
  | [] => d
  | ps@(first :: rest) =>
    let q := anchorAt d tgt
    let start := q.y - inset
    let stop := rest.foldl (fun m p => max m p.y) first.y + inset
    -- Nearer the sources, so the arrow is the longer part.
    let mid := (start + stop) / 2 - (start - stop) / 12
    let xs := q.x :: ps.map (·.x)
    let left := xs.foldl min q.x
    let right := xs.foldl max q.x
    let tree := group (#[arrow q.x (-mid) q.x (-(q.y - inset)) color head,
        line left (-mid) right (-mid) color width] ++
      (ps.map fun p => line p.x (-(p.y + inset)) p.x (-mid) color width).toArray)
    Diagram.compose d tree

/-- `d` with a polyline through `pts` (y up, like anchors). -/
def polyline (d : Picture) (pts : List Vec2) (color : Color) (width : Float := 2) : Picture :=
  Diagram.compose d (group ((pts.zip pts.tail).toArray.map fun (a, b) =>
    line a.x (-a.y) b.x (-b.y) color width))

/-- `d` with an arrow from `a` to `b` (y up, like anchors). -/
def arrowFrom (d : Picture) (a b : Vec2) (color : Color) (width : Float := 2) : Picture :=
  Diagram.compose d (arrow a.x (-a.y) b.x (-b.y) color width)

end GRHBlueprint.Diagrams.Compose
