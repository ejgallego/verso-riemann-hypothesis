import GRHBlueprint.Diagrams.Drawing
import GRHBlueprint.Diagrams.GlyphBounds

/-! # Stacked maths labels

A small TeX-style box model for figure labels that need two-dimensional layout: stacked
fractions, evaluation bars and stretched delimiters. A `Box` knows its advance width and its ink
ascent and descent, in em of the base size with y up from the baseline. They come from the
`FigureFont` advances and the `GlyphBounds` of the shipped subsets, so a label's extent is known in
Lean before any browser draws it.

Every leaf is an ordinary SVG `<text>` in the figure face, so the glyph audit still sees each run.
Structural parts are classed groups (`grh-frac` holding `grh-num`, `grh-rule` and `grh-den`;
`grh-sub`, `grh-sup`, `grh-bar` and `grh-delim`). The label itself is a `grh-math` group whose
`data-label` holds its linear reading. The audits rebuild that reading from the painted parts and
check their geometry, so a label cannot pass on its attribute alone. -/

namespace GRHBlueprint.Diagrams.MathBox

open Illuminate Drawing

/-- A laid-out mark, relative to its box's origin (left end of the baseline), in em, y up. -/
inductive Item where
  /-- A run with its baseline-left corner at `(x, y)`, at `scale` times the base size, stretched
  vertically about its baseline by `stretch` (1 except for delimiters). -/
  | run (x y scale stretch : Float) (s : String)
  /-- A filled rectangle with lower-left corner `(x, y)`. -/
  | rule (x y w h : Float)
  /-- A structural part, drawn as a group with this class. -/
  | part (cls : String) (items : Array Item)
  /-- Marks painted in their own colour, for an accent inside a label. -/
  | paint (color : Color) (items : Array Item)

instance : Inhabited Item := ⟨.rule 0 0 0 0⟩

partial def Item.shift (dx dy : Float) : Item → Item
  | .run x y k t s => .run (x + dx) (y + dy) k t s
  | .rule x y w h => .rule (x + dx) (y + dy) w h
  | .part c items => .part c (items.map (·.shift dx dy))
  | .paint c items => .paint c (items.map (·.shift dx dy))

partial def Item.scale (k : Float) : Item → Item
  | .run x y k' t s => .run (x * k) (y * k) (k * k') t s
  | .rule x y w h => .rule (x * k) (y * k) (w * k) (h * k)
  | .part c items => .part c (items.map (·.scale k))
  | .paint c items => .paint c (items.map (·.scale k))

structure Box where
  width : Float
  /-- Ink above the baseline. -/
  ascent : Float
  /-- Ink below the baseline, positive downward. -/
  descent : Float
  items : Array Item := #[]
  /-- The linear reading, in the audits' notation: `_x` for a subscript, `^{x}` for a
  superscript, `a/b` for a fraction and `|_x` for an evaluation bar. -/
  linear : String := ""
deriving Inhabited

/-- Layout parameters in em of the base size. Scripts match `Drawing.formula`'s tspans; the axis
and the rules come from the face's minus sign. -/
structure Style where
  bold : Bool := true
  scriptScale : Float := 0.78
  supShift : Float := 0.44 * 0.78
  subShift : Float := 0.24 * 0.78
  /-- Clearance between a fraction rule and the ink of its numerator and denominator. -/
  fracGap : Float := 0.16
  /-- How far the rule overhangs the wider of numerator and denominator. -/
  fracOverhang : Float := 0.08
  /-- Space outside the rule on each side (TeX's null-delimiter space). -/
  fracOuter : Float := 0.10
  /-- Rule and bar strokes, relative to the minus sign's stroke. -/
  ruleFactor : Float := 0.8
  barFactor : Float := 0.7
  /-- How far an evaluation bar extends past the ink of its body. -/
  barOvershoot : Float := 0.04
  /-- Clearance between a stretched delimiter and the ink it encloses. -/
  delimGap : Float := 0.06
  thick : Float := 5 / 18

/-- The maths axis: the centre of the face's minus sign. -/
def Style.axis (st : Style) : Float :=
  let (lo, hi) := GlyphBounds.ink st.bold "−"; (lo + hi) / 2

def Style.minusStroke (st : Style) : Float :=
  let (lo, hi) := GlyphBounds.ink st.bold "−"; hi - lo

def Style.rule (st : Style) : Float := st.minusStroke * st.ruleFactor

/-- Height of Illuminate's `central` text baseline above the alphabetic one, in em. -/
def central : Float := (FigureFont.ascent - FigureFont.descent) / 2

namespace Box

def empty : Box := { width := 0, ascent := 0, descent := 0 }

/-- A run in the face. Keep spaces inside runs only; SVG drops leading and trailing ones. -/
def text (st : Style) (s : String) : Box :=
  let (lo, hi) := GlyphBounds.ink st.bold s
  { width := FigureFont.width 1 st.bold s, ascent := hi, descent := -lo,
    items := #[.run 0 0 1 1 s], linear := s }

/-- Horizontal space that the linear reading ignores. -/
def kern (w : Float) : Box := { empty with width := w }

/-- Horizontal space that reads as a space. -/
def space (w : Float) : Box := { empty with width := w, linear := " " }

/-- The face's word space, as `Drawing.formula` sets the spaces inside its runs. -/
def wordSpace (st : Style) : Box := space (FigureFont.width 1 st.bold " ")

def moved (b : Box) (dx dy : Float) : Array Item := b.items.map (·.shift dx dy)

def scale (k : Float) (b : Box) : Box :=
  { b with width := b.width * k, ascent := b.ascent * k, descent := b.descent * k,
           items := b.items.map (·.scale k) }

def raise (dy : Float) (b : Box) : Box :=
  { b with ascent := b.ascent + dy, descent := b.descent - dy, items := b.moved 0 dy }

def wrap (cls : String) (b : Box) : Box := { b with items := #[.part cls b.items] }

/-- Paint `b` in `color` instead of the label's colour. -/
def paint (color : Color) (b : Box) : Box := { b with items := #[.paint color b.items] }

def hbox (bs : List Box) : Box :=
  bs.foldl (init := empty) fun acc b =>
    { width := acc.width + b.width, ascent := max acc.ascent b.ascent,
      descent := max acc.descent b.descent, items := acc.items ++ b.moved acc.width 0,
      linear := acc.linear ++ b.linear }

/-- A binary operator or relation between word spaces. -/
def op (st : Style) (s : String) : Box := hbox [wordSpace st, text st s, wordSpace st]

def sup (st : Style) (base e : Box) : Box :=
  { hbox [base, kern 0.03, wrap "grh-sup" (raise st.supShift (e.scale st.scriptScale))] with
    linear := base.linear ++ "^{" ++ e.linear ++ "}" }

def sub (st : Style) (base s : Box) : Box :=
  { hbox [base, kern 0.01, wrap "grh-sub" (raise (-st.subShift) (s.scale st.scriptScale))] with
    linear := base.linear ++ "_" ++ s.linear }

/-- Characters that make a fraction's numerator or denominator compound. The audits use the same
set to bracket compound parts when they rebuild a reading. -/
def compound : List Char := ['+', '−', '-', '=', '<', '>', '≤', '≥', '/', '·', '×', '⇒']

/-- The reading of a fraction part, bracketed when compound, so `(V + 2δ)/d_T` stays unambiguous. -/
def grouped (b : Box) : String :=
  if b.linear.any compound.contains then "(" ++ b.linear ++ ")" else b.linear

/-- A stacked fraction centred on the maths axis. -/
def frac (st : Style) (num den : Box) : Box :=
  let t := st.rule
  let ruleW := max num.width den.width + 2 * st.fracOverhang
  let w := ruleW + 2 * st.fracOuter
  let up := st.axis + t / 2 + st.fracGap + num.descent
  let down := st.axis - t / 2 - st.fracGap - den.ascent
  { width := w, ascent := up + num.ascent, descent := den.descent - down,
    items := #[.part "grh-frac" #[
      .part "grh-num" (num.moved ((w - num.width) / 2) up),
      .part "grh-rule" #[.rule st.fracOuter (st.axis - t / 2) ruleW t],
      .part "grh-den" (den.moved ((w - den.width) / 2) down)]],
    linear := num.grouped ++ "/" ++ den.grouped }

/-- `body` between delimiters stretched vertically to clear its ink, centred on the axis. -/
def delim (st : Style) (l r : String) (body : Box) : Box :=
  let (lo, hi) := GlyphBounds.ink st.bold (l ++ r)
  let half := max (body.ascent - st.axis) (body.descent + st.axis) + st.delimGap
  let k := max 1 (2 * half / (hi - lo))
  let dy := st.axis - (lo + hi) * k / 2
  let wl := FigureFont.width 1 st.bold l
  let wr := FigureFont.width 1 st.bold r
  let top := dy + hi * k
  let bottom := dy + lo * k
  { width := wl + body.width + wr, ascent := max body.ascent top,
    descent := max body.descent (-bottom),
    items := #[.part "grh-delim" (#[.run 0 dy 1 k l] ++ body.moved wl 0 ++
      #[.run (wl + body.width) dy 1 k r])],
    linear := l ++ body.linear ++ r }

/-- The entries of a matrix without its brackets, centred on the axis. Each column is centred on
its widest entry and the columns are `colSep` apart. Rows are `rowSep` apart baseline to baseline,
and every row is as tall as the tallest entry, so the rows keep one rhythm whatever their
content. The parts are a `grh-matrix` group of `grh-mrow` groups of `grh-cell` groups in reading
order, and the linear reading lists the rows, as in `[2, 1], [0, 1]`. -/
def grid (st : Style) (rows : List (List Box)) (colSep : Float := 0.75) (rowSep : Float := 1.3) :
    Box :=
  let cols := rows.foldl (fun m r => max m r.length) 0
  let widths := (List.range cols).map fun j => rows.foldl (fun m r => max m (r.getD j empty).width) 0
  let lefts := (widths.foldl (fun (acc, x) w => (acc ++ [x], x + w + colSep)) (([] : List Float), 0)).1
  let width := widths.foldl (· + ·) 0 + colSep * (cols - 1).toFloat
  let asc := rows.foldl (fun m r => r.foldl (fun m b => max m b.ascent) m) 0
  let desc := rows.foldl (fun m r => r.foldl (fun m b => max m b.descent) m) 0
  let span := rowSep * (rows.length - 1).toFloat
  -- The first baseline, so the rows' ink is centred on the axis.
  let top := st.axis + (span + desc - asc) / 2
  let cell := fun (i j : Nat) (b : Box) =>
    Item.part "grh-cell" (b.moved (lefts.getD j 0 + ((widths.getD j 0) - b.width) / 2)
      (top - rowSep * i.toFloat))
  { width, ascent := top + asc, descent := desc + span - top,
    items := #[.part "grh-matrix" (rows.toArray.mapIdx fun i r =>
      Item.part "grh-mrow" (r.toArray.mapIdx fun j b => cell i j b))],
    linear := ", ".intercalate (rows.map fun r => "[" ++ ", ".intercalate (r.map (·.linear)) ++ "]") }

/-- A matrix between square brackets stretched over its rows, read as `[[2, 1], [0, 1]]`. -/
def matrix (st : Style) (rows : List (List Box)) (pad : Float := 0.14) : Box :=
  delim st "[" "]" (hbox [kern pad, grid st rows, kern pad])

/-- `body|_{s}`: a bar symmetric about the axis that clears the body's ink, with the script at
its foot, as TeX sets `\left.\right|_{…}`. -/
def evalBar (st : Style) (body s : Box) : Box :=
  let t := st.minusStroke * st.barFactor
  let half := max (body.ascent - st.axis) (body.descent + st.axis) + st.barOvershoot
  let bottom := st.axis - half
  let script := s.scale st.scriptScale
  let base := bottom - 0.03
  let barX := body.width + 0.08
  let scriptX := barX + t + 0.08
  { width := scriptX + script.width, ascent := max body.ascent (st.axis + half),
    descent := max body.descent (max (-bottom) (script.descent - base)),
    items := body.items ++ #[.part "grh-bar" #[.rule barX bottom t (2 * half)],
      .part "grh-sub" (script.moved scriptX base)],
    linear := body.linear ++ "|_" ++ s.linear }

end Box

partial def Item.picture (size : Float) (color : Color) (bold : Bool) : Item → Picture
  | .run x y k t s =>
    let fs := size * k
    let glyph := (Diagram.text s { fontFamily := FigureFont.family, fontSize := fs, color, bold,
                                   anchor := .start }).translate 0 (central * fs)
    (if t == 1 then glyph else glyph.scaleXY 1 t).translate (x * size) (y * size)
  | .rule x y w h =>
    (Diagram.rect (w * size) (h * size) color { width := 0 }).translate
      ((x + w / 2) * size) ((y + h / 2) * size)
  | .part cls items => .foreign (.mathPart cls [] none) (group (items.map (·.picture size color bold)))
  | .paint c items => group (items.map (·.picture size c bold))

/-- Draw a label centred horizontally on `cx` with its baseline's central line at `y`, where
`Drawing.formula` would put a single-line label. -/
def Box.draw (b : Box) (st : Style) (cx y : Float) (size : Nat) (color : Color := ink) : Picture :=
  let fs := size.toFloat
  let label := " ".intercalate (b.linear.splitOn " " |>.filter (· ≠ ""))
  let body := group (b.items.map (·.picture fs color st.bold))
  (Diagram.foreign (.mathPart "grh-math" [("data-label", label), ("stroke", "none")] none) body).translate
    (cx - b.width * fs / 2) (-(y + central * fs))

/-- Draw a label centred horizontally on `cx` with its ink centred vertically on `cy`. -/
def Box.drawInkCentred (b : Box) (st : Style) (cx cy : Float) (size : Nat) (color : Color := ink) :
    Picture :=
  let fs := size.toFloat
  b.draw st cx (cy + (b.ascent - b.descent) * fs / 2 - central * fs) size color

end GRHBlueprint.Diagrams.MathBox
