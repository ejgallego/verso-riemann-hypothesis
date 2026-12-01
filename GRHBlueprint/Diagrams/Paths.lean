import GRHBlueprint.Diagrams.Drawing

namespace GRHBlueprint.Diagrams

open Drawing

private def chainNode (x y : Float) (label : String)
    (fill accent : Illuminate.Color) : Array Picture :=
  #[rect (x - 43) (y - 31) 86 62 fill accent, text x y label 31 accent 700 "middle"]

/-- The two paths on forms in the seesaw identity. -/
def seesaw : Scene where
  id := "seesaw"
  height := 397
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
  body :=
    #[text 320 43 "Upper chain (composite lift)" 27 blue 700 "middle",
      text 320 312 "Lower chain" 27 teal 700 "middle",
      arrow 132 102 185 102 blue 3,
      arrow 282 102 341 102 blue 3,
      arrow 430 102 507 102 blue 3,
      arrow 132 251 185 251 teal 3,
      arrow 282 251 341 251 teal 3,
      arrow 430 251 507 251 teal 3,
      arrow 84 139 84 214 teal 3,
      arrow 556 139 556 214 blue 3,
      text 101 176 "Poincaré map" 23 teal 600,
      text 539 176 "Restriction" 23 blue 600 "end",
      text 389 102 "⋯" 33 muted 700 "middle",
      text 389 251 "⋯" 33 muted 700 "middle",
      rect 40 337 560 46 blueTint,
      text 320 360 "Lower result = c · upper result, c ≠ 0" 25 ink 600 "middle"] ++
    chainNode 84 102 "X₀" blueTint blue ++ chainNode 235 102 "X₁" blueTint blue ++
    chainNode 556 102 "Xₘ" blueTint blue ++
    chainNode 84 251 "Y₀" tealTint teal ++ chainNode 235 251 "Y₁" tealTint teal ++
    chainNode 556 251 "Yₘ" tealTint teal

private def turnTint : Illuminate.Color := .rgb 237 225 248

private def gridHalf (corner : Illuminate.Vec2) (fill : Illuminate.Color) : Picture :=
  let triangle := Illuminate.PathData.empty
    |>.moveTo ⟨168, -432⟩ |>.lineTo corner |>.lineTo ⟨488, -112⟩ |>.close
  Illuminate.Diagram.fromPath triangle fill { color := .transparent }

private def sweepGrid : Array Picture :=
  let columns : Array Float := #[168, 248, 328, 408, 488]
  let rows : Array Float := #[112, 192, 272, 352, 432]
  (columns.map fun x => line x 112 x 432 outline 1) ++
  (rows.map fun y => line 168 y 488 y outline 1)

-- In the schematic grid the path meets the diagonal at (2,2), then goes via (1,2) to (1,3).
private def intermediatePath : Array Picture :=
  #[line 488 432 408 432 muted 3 .dashed,
    line 408 432 408 352 muted 3 .dashed,
    line 408 352 328 352 muted 3 .dashed,
    line 328 352 328 272 muted 3 .dashed,
    line 328 272 248 272 muted 3 .dashed,
    line 248 272 248 192 muted 3 .dashed,
    line 248 192 168 192 muted 3 .dashed,
    line 168 192 168 112 muted 3 .dashed]

/-- The first and last paths, with an intermediate path through the enlarged square. -/
def exchange : Scene where
  id := "exchange"
  height := 1010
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
  body :=
    #[text 48 37 "From first path to last path" 28 ink 700,
      text 48 79 "Schematic 4 × 4 grid" 22 muted,
      gridHalf ⟨168, -112⟩ blueTint,
      gridHalf ⟨488, -432⟩ tealTint,
      rect 248 192 80 80 turnTint .transparent 0] ++ sweepGrid ++
    #[line 168 432 488 112 blue 2 .dotted,
      line 488 432 168 432 teal 5,
      line 168 432 168 112 teal 5,
      line 488 432 488 112 amber 5,
      line 488 112 168 112 amber 5,
      arrow 372 432 302 432 teal 5,
      arrow 168 306 168 240 teal 5,
      arrow 488 306 488 240 amber 5,
      arrow 372 112 302 112 amber 5] ++ intermediatePath ++
    #[circle 168 112 9 ink,
      circle 488 432 9 ink,
      circle 248 272 7 white muted,
      text 148 112 "End" 22 ink 700 "end",
      text 148 150 "(0,m)" 22 muted 400 "end",
      text 509 404 "Start" 22 ink 700,
      text 509 443 "(m,0)" 22 muted,
      text 149 435 "(0,0)" 23 teal 600 "end",
      text 508 112 "(m,m)" 23 amber 600,
      text 208 151 "Y grid" 23 blue 600 "middle",
      text 448 392 "Ỹ grid" 23 teal 600 "middle",
      line 79 497 115 497 teal 5,
      text 128 497 "First path" 24 teal 600,
      line 370 497 406 497 amber 5,
      text 418 497 "Last path" 24 amber 600,
      line 79 536 115 536 muted 3 .dashed,
      text 128 536 "Intermediate path" 24 muted 600,
      rect 370 526 36 20 turnTint outline 3,
      text 418 536 "Turn square" 24 ink 600,
      rect 144 571 352 49 blueTint,
      text 320 595 "m² turns · one per square" 24 ink 700 "middle",
      line 48 643 592 643 outline 1,
      text 48 678 "One square turn" 28 ink 700,
      text 48 718 "The highlighted square, enlarged" 22 muted,
      rect 211 755 218 168 turnTint .transparent 0,
      line 429 923 211 923 muted 4 .dashed,
      line 211 923 211 755 muted 4 .dashed,
      line 429 923 429 755 blue 5,
      line 429 755 211 755 blue 5,
      arrow 349 923 286 923 muted 4,
      arrow 211 872 211 819 muted 4,
      arrow 429 872 429 819 blue 5,
      arrow 349 755 286 755 blue 5,
      circle 211 755 8 ink,
      circle 429 923 8 ink,
      circle 211 923 7 white muted,
      circle 429 755 7 white blue,
      text 188 755 "(i,j+1)" 24 ink 400 "end",
      text 450 755 "(i+1,j+1)" 24 blue 600,
      text 188 839 "Before" 24 muted 700 "end",
      text 450 839 "After" 24 blue 700,
      text 188 923 "(i,j)" 24 muted 600 "end",
      text 450 923 "(i+1,j)" 24 ink,
      circle 94 974 8 ink,
      text 119 974 "Fixed ends" 24 ink 600,
      circle 331 974 8 white muted,
      text 356 974 "Corner that flips" 24 ink 600]

end GRHBlueprint.Diagrams
