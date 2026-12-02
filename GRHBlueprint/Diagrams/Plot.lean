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
    items := items ++ #[line p.left y right y outline (if v == 0 then 2 else 1),
      line (p.left - 6) y p.left y muted, text (p.left - 14) y label 25 muted 400 "end"]
  for (v, label) in xs do
    let x := p.x v
    items := items ++ #[line x bottom x (bottom + 6) muted,
      text x (bottom + 23) label 25 muted 400 "middle"]
  return group items

/-- Sample a continuous function from start to stop, including both endpoints. -/
def Frame.curve (p : Frame) (f : Float → Float) (start stop : Float) (segments : Nat)
    (color : Color) (width : Float) (dash : StrokeDash := .solid) : Picture := Id.run do
  let count := max 1 segments
  let mut path := PathData.empty.moveTo ⟨p.x start, -(p.y (f start))⟩
  for i in [1:count+1] do
    let t := start + (stop - start) * i.toFloat / count.toFloat
    path := path.lineTo ⟨p.x t, -(p.y (f t))⟩
  return Diagram.fromPath path .none { color, width, dash, lineJoin := .round }

def Frame.samples (p : Frame) (f : Float → Float) (inputs : Array Nat)
    (radius : Float) (fill border : Color) : Picture :=
  group <| inputs.map fun n => circle (p.x n.toFloat) (p.y (f n.toFloat)) radius fill border

end GRHBlueprint.Diagrams.Plot
