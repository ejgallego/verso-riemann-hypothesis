import Illuminate.Backend.SVG
import Illuminate.Diagram

namespace GRHBlueprint.Diagrams.Drawing

open Illuminate

abbrev Picture := Diagram SVG

def ink : Color := .rgb 24 38 59
def muted : Color := .rgb 70 88 115
def outline : Color := .rgb 115 134 160
def teal : Color := .rgb 17 107 102
def tealTint : Color := .rgb 232 244 241
def blue : Color := .rgb 23 72 139
def blueTint : Color := .rgb 237 243 252
def amber : Color := .rgb 143 74 22
def amberTint : Color := .rgb 255 241 223
def white : Color := .white

/-- A fixed-size drawing with a text alternative and a visible caption. Coordinates start at the
upper left of the canvas. -/
structure Scene where
  id : String
  height : Nat
  title : String
  desc : String
  caption : String
  body : Array Picture
  width : Nat := 640

def group (items : Array Picture) : Picture := items.foldl Diagram.compose .empty

private def point (x y : Float) : Vec2 := ⟨x, -y⟩

private def place (x y : Float) (drawing : Picture) : Picture := drawing.translate x (-y)

private def stroke (color : Color) (width : Float := 2) (dash : StrokeDash := .solid) : Stroke :=
  { color, width, dash, lineCap := .round, lineJoin := .round }

def text (x y : Float) (s : String) (size : Nat := 26) (color : Color := ink)
    (weight : Nat := 400) (anchor : String := "start") : Picture :=
  let align := match anchor with
    | "middle" => TextAnchor.middle
    | "end" => .«end»
    | _ => .start
  place x y (Diagram.text s {
    fontFamily := "system-ui, sans-serif", fontSize := size.toFloat, color,
    bold := weight ≥ 600, anchor := align })

/-- Set a single centered line in bold, with a different color on selected spans. -/
def coloredText (x y : Float) (size : Nat) (spans : List (String × Color)) : Picture :=
  let styled := spans.map fun (s, color) =>
    ({ fontFamily := "system-ui, sans-serif", fontSize := size.toFloat, color, bold := true }, s)
  place x y (Diagram.styledLines [styled])

def line (x1 y1 x2 y2 : Float) (color : Color := outline) (width : Float := 2)
    (dash : StrokeDash := .solid) : Picture :=
  Diagram.line (point x1 y1) (point x2 y2) (stroke color width dash)

def arrow (x1 y1 x2 y2 : Float) (color : Color := outline) (width : Float := 2) : Picture :=
  let dx := x2 - x1
  let dy := y2 - y1
  let length := (dx * dx + dy * dy).sqrt
  if length == 0 then .empty else
    let ux := dx / length
    let uy := dy / length
    let headLength := min (3 * width + 6) (length / 2)
    let halfSpan := headLength / 2
    let baseX := x2 - headLength * ux
    let baseY := y2 - headLength * uy
    let head := PathData.empty
      |>.moveTo (point x2 y2)
      |>.lineTo (point (baseX - halfSpan * uy) (baseY + halfSpan * ux))
      |>.lineTo (point (baseX + halfSpan * uy) (baseY - halfSpan * ux))
      |>.close
    group #[line x1 y1 baseX baseY color width,
      Diagram.fromPath head color (stroke Color.transparent)]

def rect (x y w h : Float) (fill : Color) (border : Color := Color.transparent)
    (radius : Float := 12) : Picture :=
  let drawing := if radius == 0 then Diagram.rect w h fill (stroke border)
    else Diagram.roundedRect w h radius fill (stroke border)
  place (x + w / 2) (y + h / 2) drawing

def circle (cx cy r : Float) (fill : Color) (border : Color := Color.transparent) : Picture :=
  place cx cy (Diagram.circle r fill (stroke border))

/-- Render only the drawing commands. The figure wrapper supplies the viewport and accessible
name. Illuminate's native SVG renderer uses the same y-axis flip. -/
def Scene.svgBody (scene : Scene) : String :=
  let commands := (group scene.body).compile
  "<g transform=\"scale(1,-1)\">\n" ++
    "\n".intercalate (commands.toList.map fun cmd => Svg.renderCmd cmd (scene.id ++ "-")) ++
    "\n</g>"

end GRHBlueprint.Diagrams.Drawing
