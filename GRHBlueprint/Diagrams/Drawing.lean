import Illuminate.Backend.SVG
import Illuminate.Diagram
import GRHBlueprint.Diagrams.FigureFont

namespace GRHBlueprint.Diagrams.Drawing

open Illuminate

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

inductive FormulaBaseline where
  | normal
  | subscript
  | superscript

/-- A span in a centered math label. Formula text inherits its color unless a span overrides it. -/
structure FormulaSpan where
  label : String
  color : Option Color := none
  baseline : FormulaBaseline := .normal

instance : Coe String FormulaSpan := ⟨fun label => { label }⟩

def accent (label : String) (color : Color) : FormulaSpan := { label, color := some color }

def subscript (label : String) : FormulaSpan := { label, baseline := .subscript }

def superscript (label : String) : FormulaSpan := { label, baseline := .superscript }

/-- SVG extensions to Illuminate's geometric primitives. -/
inductive FigureSvg where
  | formula (size : Nat) (color : Color) (spans : List FormulaSpan)
  | link (href label : String)
  /-- A part of a stacked maths label (see `MathBox`): a group with one class, extra attributes
  and an optional SVG title. Audits read the label back from these classed parts. -/
  | mathPart (cls : String) (attrs : List (String × String)) (title : Option String)

abbrev Picture := Diagram FigureSvg

instance : Backend FigureSvg where
  envelope _ inner := inner
  trace _ inner := inner
  strokeTrace _ inner := inner
  compile mark inner := (#[DrawCmd.pushForeign mark] ++ inner).push (.popForeign mark)

/-- The embedded face (see `FigureFont`), so every reader gets the glyphs and advances Lean
measures. The system faces remain only as a fallback while the web font loads or fails. -/
private def figureFontFamily := FigureFont.family

private def cssColor (color : Color) : String := s!"rgb({color.r},{color.g},{color.b})"

/-- A palette colour's semantic role in the figure stylesheet. -/
structure PaintRole where
  name : String
  color : Color
  /-- The VersoBlueprint token this role follows, if one fits. -/
  token : Option String

/-- Roles for the palette. Colours with no fitting VersoBlueprint token keep their literal value. -/
def paintRoles : List PaintRole := [
  ⟨"ink", ink, some "--bp-color-text-strong"⟩,
  ⟨"muted", muted, some "--bp-color-text-subtle"⟩,
  ⟨"outline", outline, some "--bp-color-text-faint"⟩,
  ⟨"blue", blue, none⟩,
  ⟨"blue-tint", blueTint, some "--bp-color-focus-surface"⟩,
  ⟨"teal", teal, none⟩,
  ⟨"teal-tint", tealTint, none⟩,
  ⟨"amber", amber, some "--bp-color-status-warning-strong"⟩,
  ⟨"amber-tint", amberTint, some "--bp-color-surface-warn"⟩,
  ⟨"surface", white, some "--bp-color-surface"⟩]

/-- Figure CSS that repaints each literal palette colour through its role: a `--grh-paint-*`
custom property on `.grh-figure`, set from the role's token with the literal as the fallback.
The SVG keeps its literal fills and strokes, so it renders unchanged without this stylesheet, as
in the standalone cut-off presets. VersoBlueprint has no dark theme yet; once it does, its token
values carry the figures with it. -/
def paintRoleCss : String :=
  let vars := paintRoles.map fun r =>
    let lit := cssColor r.color
    s!"  --grh-paint-{r.name}: " ++ (r.token.map (s!"var({·}, {lit})") |>.getD lit) ++ ";"
  let rules := paintRoles.map fun r =>
    let lit := cssColor r.color
    s!".grh-figure [fill=\"{lit}\"] \{ fill: var(--grh-paint-{r.name}); }\n" ++
    s!".grh-figure [stroke=\"{lit}\"] \{ stroke: var(--grh-paint-{r.name}); }"
  ".grh-figure {\n" ++ "\n".intercalate vars ++ "\n}\n" ++ "\n".intercalate rules ++ "\n"

private def formulaSpanSvg (span : FormulaSpan) : String :=
  let fill := span.color.map (fun color => s!" fill=\"{cssColor color}\"") |>.getD ""
  let shift := match span.baseline with
    | .normal => ""
    | .subscript => " baseline-shift=\"-0.24em\" font-size=\"0.78em\""
    | .superscript => " baseline-shift=\"0.44em\" font-size=\"0.78em\""
  s!"<tspan{fill}{shift}>{escapeXml span.label}</tspan>"

instance : BackendRender FigureSvg where
  renderOpen
    | .formula size color spans =>
      "<text text-anchor=\"middle\" dominant-baseline=\"central\" transform=\"scale(1,-1)\" " ++
      s!"xml:space=\"preserve\" font-family=\"{figureFontFamily}\" font-weight=\"bold\" " ++
      s!"font-size=\"{size}\" fill=\"{cssColor color}\">" ++
      "".intercalate (spans.map formulaSpanSvg) ++ "</text>"
    | .link href label =>
      s!"<a class=\"grh-spine-link\" href=\"{escapeXml href}\" aria-label=\"{escapeXml label}\">"
    | .mathPart cls attrs title =>
      s!"<g class=\"{cls}\"" ++ String.join (attrs.map fun (k, v) => s!" {k}=\"{escapeXml v}\"") ++ ">" ++
        (title.map (s!"<title>{escapeXml ·}</title>") |>.getD "")
  renderClose
    | .formula .. => ""
    | .link .. => "</a>"
    | .mathPart .. => "</g>"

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
  interactive : Bool := false

def group (items : Array Picture) : Picture := items.foldl Diagram.compose .empty

/-- Wrap the artwork and its painted hit area in one SVG hyperlink. -/
def link (href label : String) (items : Array Picture) : Picture :=
  .foreign (.link href label) (group items)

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
    fontFamily := figureFontFamily, fontSize := size.toFloat, color,
    bold := weight ≥ 600, anchor := align })

/-- A centered math label with SVG subscripts that flow with the adjacent spans. -/
def formula (x y : Float) (size : Nat) (spans : List FormulaSpan) (color : Color := ink) : Picture :=
  place x y (.foreign (.formula size color spans) .empty)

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
