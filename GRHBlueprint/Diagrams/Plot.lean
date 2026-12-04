import GRHBlueprint.Diagrams.Drawing

namespace GRHBlueprint.Diagrams.Plot

open Drawing Illuminate

/-- Linear data domains and their viewport in the scene's top-left coordinate system.
Both domains are increasing. -/
structure Frame where
  xMin : Float
  xMax : Float
  yMin : Float
  yMax : Float
  left : Float
  top : Float
  width : Float
  height : Float

def Frame.x (p : Frame) (t : Float) : Float :=
  p.left + p.width * (t - p.xMin) / (p.xMax - p.xMin)

def Frame.y (p : Frame) (w : Float) : Float :=
  p.top + p.height * (p.yMax - w) / (p.yMax - p.yMin)

/-- Draw a horizontal number line with exact data-coordinate ticks on a linear frame. -/
def Frame.numberLine (p : Frame) (y : Float) (ticks : Array (Float × String)) : Picture :=
  group <| #[line p.left y (p.left + p.width) y muted 2] ++ ticks.flatMap fun (v, label) =>
    #[line (p.x v) (y - 5) (p.x v) (y + 6) muted,
      text (p.x v) (y + 23) label 24 muted 400 "middle"]

/-- Only data marks are clipped. Axis labels remain in the page margin. -/
def Frame.clip (p : Frame) (marks : Array Picture) : Picture :=
  let cx := p.left + p.width / 2
  let cy := p.top + p.height / 2
  ((group marks).translate (-cx) cy |>.clipRect p.width p.height).translate cx (-cy)

def Frame.axes (p : Frame) (xs ys : Array (Float × String)) : Picture := Id.run do
  let bottom := p.top + p.height
  let right := p.left + p.width
  let mut items := #[line p.left p.top p.left bottom muted 2,
    line p.left bottom right bottom muted 2]
  for (v, label) in ys do
    let y := p.y v
    items := items ++ #[line p.left y right y outline 1,
      line (p.left - 6) y p.left y muted, text (p.left - 14) y label 25 muted 400 "end"]
  for (v, label) in xs do
    let x := p.x v
    items := items ++ #[line x bottom x (bottom + 6) muted,
      text x (bottom + 23) label 25 muted 400 "middle"]
  return group items

/-- Label a base-2 vertical axis with positive values in the original data units. -/
def Frame.log₂Axes (p : Frame) (xs ys : Array (Float × String)) : Picture :=
  p.axes xs (ys.map fun (v, label) => (v.log2, label))

/-- The same line and marker styles identify a series in the plot and in its legend. -/
structure Series where
  label : List FormulaSpan
  value : Float → Float
  color : Color
  radius : Float
  openMarker : Bool := false
  width : Float := 4
  dash : StrokeDash := .solid

private def Series.marker (s : Series) (x y : Float) : Picture :=
  circle x y s.radius (if s.openMarker then white else s.color) s.color

def Series.legend (s : Series) (x labelX y : Float) : Picture :=
  group #[line (x - 32) y (x + 32) y s.color s.width s.dash, s.marker x y,
    formula labelX y 28 s.label s.color]

/-- Include endpoints and every interior breakpoint as exact vertices of the sampled curve. -/
def Frame.curve (p : Frame) (s : Series) (start stop : Float) (segments : Nat)
    (breakpoints : Array Float := #[]) : Picture := Id.run do
  let count := max 1 segments
  let grid := (Array.range (count - 1)).map fun i =>
    start + (stop - start) * (i + 1).toFloat / count.toFloat
  let interior := breakpoints.filter fun t => min start stop < t && t < max start stop
  let vertices := (grid ++ interior).qsort (fun a b => if start ≤ stop then a < b else a > b)
  let pointAt := fun t => (⟨p.x t, -(p.y (s.value t))⟩ : Vec2)
  let mut path := PathData.empty.moveTo (pointAt start)
  let mut last := start
  for t in vertices.push stop do
    if t != last then
      path := path.lineTo (pointAt t)
      last := t
  return Diagram.fromStroke path {
    color := s.color, width := s.width, dash := s.dash, lineJoin := .round }

def Frame.samples (p : Frame) (s : Series) (inputs : Array Nat) : Picture :=
  group <| inputs.map fun n => s.marker (p.x n.toFloat) (p.y (s.value n.toFloat))

end GRHBlueprint.Diagrams.Plot
