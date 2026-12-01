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
    "The upper route runs right from X₀ via X₁ to Xₘ and then down by restriction to Yₘ. " ++
    "The lower route runs down from X₀ to Y₀ by the Poincaré map, then right via Y₁ to Yₘ. " ++
    "The lower result is c times the upper result, with c nonzero."
  caption :=
    "The upper route uses a twist-dependent finite combination of translated lifts " ++
    "and ends by restriction. For fixed Poincaré data, the lower result equals a single " ++
    "nonzero scalar c times the upper result for every twist and ramified source form."
  body :=
    #[text 320 43 "Upper lifts" 27 blue 700 "middle",
      text 320 312 "Lower lifts" 27 teal 700 "middle",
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
      rect 95 337 450 46 blueTint,
      text 320 360 "Lower result = c · upper result" 25 ink 600 "middle"] ++
    chainNode 84 102 "X₀" blueTint blue ++ chainNode 235 102 "X₁" blueTint blue ++
    chainNode 556 102 "Xₘ" blueTint blue ++
    chainNode 84 251 "Y₀" tealTint teal ++ chainNode 235 251 "Y₁" tealTint teal ++
    chainNode 556 251 "Yₘ" tealTint teal

private def sweepGrid : Array Picture :=
  let columns : Array Float := #[168, 248, 328, 408, 488]
  let rows : Array Float := #[112, 192, 272, 352, 432]
  (columns.map fun x => line x 112 x 432 outline 1) ++
  (rows.map fun y => line 168 y 488 y outline 1)

/-- The first and last paths and an enlarged turn above the diagonal. -/
def exchange : Scene where
  id := "exchange"
  height := 944
  title := "The first and last paths and a square turn"
  desc :=
    "The four-by-four grid is schematic. Both paths go from (m,0) at bottom right to (0,m) " ++
    "at top left. The first path goes left and then up via (0,0). The last goes up and then " ++
    "left via (m,m). The diagonal separates the Ỹ grid on the lower-right from the Y grid " ++
    "on the upper-left. An inset enlarges one square and shows the left-then-up corner (i,j) " ++
    "changing to the up-then-left corner (i+1,j+1), with the endpoints fixed."
  caption :=
    "A path moves left or up, from the Ỹ grid to the Y grid across the diagonal. Each turn " ++
    "switches the route around one unit square. The first and last paths enclose m² squares, " ++
    "so the transfer of periods from the first to the last uses one turn per square."
  body :=
    #[text 48 37 "From first path to last path" 28 ink 700,
      text 48 79 "Schematic 4 × 4 grid" 22 muted,
      rect 168 112 320 320 white,
      rect 248 192 80 80 blueTint] ++ sweepGrid ++
    #[line 168 432 488 112 blue 2 .dashed,
      line 488 432 168 432 teal 5,
      line 168 432 168 112 teal 5,
      line 488 432 488 112 amber 5,
      line 488 112 168 112 amber 5,
      arrow 372 432 302 432 teal 5,
      arrow 168 306 168 240 teal 5,
      arrow 488 306 488 240 amber 5,
      arrow 372 112 302 112 amber 5,
      circle 168 112 9 ink,
      circle 488 432 9 ink,
      circle 168 432 7 white teal,
      circle 488 112 7 white amber,
      text 148 112 "End" 22 ink 700 "end",
      text 148 150 "(0,m)" 22 muted 400 "end",
      text 509 404 "Start" 22 ink 700,
      text 509 443 "(m,0)" 22 muted,
      text 149 435 "(0,0)" 23 teal 600 "end",
      text 508 112 "(m,m)" 23 amber 600,
      text 148 191 "Y grid" 23 blue 600 "end",
      text 509 365 "Ỹ grid" 23 blue 600,
      line 79 497 115 497 teal 5,
      text 128 497 "First path" 24 teal 600,
      line 355 497 391 497 amber 5,
      text 404 497 "Last path" 24 amber 600,
      rect 144 529 352 49 blueTint,
      text 320 553 "m² turns · one per square" 24 ink 700 "middle",
      line 48 608 592 608 outline 1,
      text 48 645 "One square turn" 28 ink 700,
      text 48 685 "The highlighted square, enlarged" 22 muted,
      rect 211 728 218 168 blueTint blue 0,
      line 429 896 211 896 teal 5,
      line 211 896 211 728 teal 5,
      line 429 896 429 728 amber 5,
      line 429 728 211 728 amber 5,
      arrow 349 896 286 896 teal 5,
      arrow 211 845 211 792 teal 5,
      arrow 429 845 429 792 amber 5,
      arrow 349 728 286 728 amber 5,
      circle 211 728 8 ink,
      circle 429 896 8 ink,
      circle 211 896 7 white teal,
      circle 429 728 7 white amber,
      text 188 728 "(i,j+1)" 24 ink 400 "end",
      text 450 728 "(i+1,j+1)" 24 amber 600,
      text 188 818 "Before" 24 teal 700 "end",
      text 450 818 "After" 24 amber 700,
      text 188 896 "(i,j)" 24 teal 600 "end",
      text 450 896 "(i+1,j)" 24 ink]

end GRHBlueprint.Diagrams
