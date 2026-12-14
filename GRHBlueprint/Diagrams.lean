import VersoManual
import VersoUtil.BinFiles
import GRHBlueprint.Diagrams.Proof
import GRHBlueprint.Diagrams.Paths
import GRHBlueprint.Diagrams.Foundations
import GRHBlueprint.Diagrams.LongForms
import GRHBlueprint.Diagrams.PrimeRemainders
import GRHBlueprint.Diagrams.WaveFour
import GRHBlueprint.Diagrams.RemainderTerms
import GRHBlueprint.Diagrams.ColengthFamily

namespace GRHBlueprint.Diagrams

open Lean Verso ArgParse Doc Elab Genre.Manual
open Drawing

private def sceneFor (key : String) : Option Scene :=
  [criticalStrip, cancellation, seesaw, exchange, spine, places, spanning, twists,
    longForms, primeRemainders, cutoffKernel, greedyTranslates, remainderExponents, remainderTerms,
    colengthFamily].find? (·.id == key)

private def sceneFromJson (data : Json) : Option Scene := do
  let .str key := data | none
  sceneFor key

open Verso.Output.Html in
private def figureHtml (scene : Scene) : Verso.Output.Html :=
  let figureId := "grh-figure-" ++ scene.id
  let titleId := figureId ++ "-title"
  let descId := figureId ++ "-desc"
  let viewBox := s!"0 0 {scene.width} {scene.height}"
  -- An image role hides descendants from assistive technology, including SVG links.
  let role := if scene.interactive then "group" else "img"
  html%{
    <figure id={figureId} class="grh-figure">
      <svg xmlns="http://www.w3.org/2000/svg" viewBox={viewBox}
          width={toString scene.width} height={toString scene.height}
          role={role} aria-labelledby={titleId} aria-describedby={descId}>
        <title id={titleId}>{Lean.Html.text scene.title}</title>
        <desc id={descId}>{Lean.Html.text scene.desc}</desc>
        {Lean.Html.raw scene.svgBody}
      </svg>
      <figcaption>{Lean.Html.text scene.caption}</figcaption>
    </figure>
  }

/-- The embedded figure face (`FigureFont`) with its README and licence notices, served under
`-verso-data/fonts/`. Lake does not track `include_bin_dir`; `FigureFont.buildId` hashes these
files, and this module imports `FigureFont` through the scenes, so new bytes rebuild it. -/
private def figureFontFiles : Array (String × ByteArray) :=
  (include_bin_dir "Diagrams/fonts").filterMap fun (name, contents) =>
    let name := name.dropPrefix "Diagrams/" |>.copy
    if name.endsWith ".woff2" || name.startsWith "fonts/LICENSES/" || name == "fonts/README.txt" then
      some (name, contents)
    else none

private def explorerFiles : Std.HashSet DataFile := Id.run do
  let mut files := Std.HashSet.emptyWithCapacity
  for (name, contents) in figureFontFiles do
    files := files.insert ⟨name, contents⟩
  files := files.insert ⟨"cutoff/explorer.mjs", (include_str "Diagrams/explorer.mjs").toUTF8⟩
  for (x, y) in #[(2, 4), (2, 5), (3, 6)] do
    files := files.insert ⟨s!"cutoff/preset-{x}-{y}.svg", (cutoffExplorerSvg (2*x) (2*y)).toUTF8⟩
  return files

block_extension Block.grhFigure (key : String) where
  data := Json.str key
  traverse _ _ _ := pure none
  toHtml := some fun _ _ _ data _ => do
    let some scene := sceneFromJson data
      | reportError "Invalid GRH figure data" *> pure .empty
    let figure := figureHtml scene
    if scene.id == "cutoff-kernel" then
      pure <| .seq #[figure, html%{<script type="module" src="-verso-data/cutoff/explorer.mjs"></script>}]
    else pure figure
  toTeX := some fun _ _ _ data _ => do
    let some scene := sceneFromJson data
      | reportError "Invalid GRH figure data" *> pure .empty
    pure (.text (scene.title ++ ". " ++ scene.desc ++ " " ++ scene.caption))
  extraDataFiles := explorerFiles
  -- The `@font-face` rules use `-verso-data/fonts/` URLs, which resolve against each page's `<base>`.
  -- `paintRoleCss` maps the figure palette onto VersoBlueprint's colour tokens.
  extraCss := [include_str "Diagrams/fonts/face.css", paintRoleCss, r#"
.grh-cutoff-explorer {
  max-inline-size: min(100%, 30rem);
  margin: 1.25rem auto;
}
.grh-cutoff-explorer fieldset { margin: .5rem 0; border: 0; padding: 0; }
.grh-cutoff-explorer label { display: inline-flex; gap: .25rem; padding: .35rem .65rem .35rem 0; }
.grh-cutoff-explorer img { display: block; width: 100%; background: white; }
.grh-cutoff-explorer output { display: block; margin: .4rem 0; }
@media screen { #grh-figure-cutoff-kernel.exploring { display: none; } }
@media print { .grh-cutoff-explorer { display: none; } }
.grh-figure {
  max-inline-size: min(100%, 30rem);
  margin-block: 1.75rem;
  margin-inline: auto;
}
/* Lay figure text out from unrounded font metrics, so label widths scale exactly with the figure
   and match the advances Lean measures (Chromium otherwise rounds advances at small sizes). */
.grh-figure text {
  text-rendering: geometricPrecision;
}
.grh-figure > svg {
  display: block;
  box-sizing: border-box;
  inline-size: 100%;
  block-size: auto;
  background: var(--bp-color-surface, #ffffff);
  border: 1px solid var(--bp-color-border-panel, #dbe4ee);
  border-radius: var(--bp-radius-lg, 0.5rem);
}
/* Keep linked figure titles below the view controls after a fragment jump. */
#grh-figure-exchange {
  scroll-margin-top: max(8rem, calc(64rem - 100dvh));
}
/* The taller completion diagram needs more clearance when Reader controls wrap. */
#grh-figure-long-forms {
  scroll-margin-top: max(8rem, calc(86rem - 100dvh));
}
#grh-figure-spine .grh-spine-link {
  cursor: pointer;
}
#grh-figure-spine .grh-spine-link:is(:hover, :focus-visible) text {
  text-decoration: underline;
}
#grh-figure-spine .grh-spine-link:focus-visible > g:first-child > path[stroke] {
  stroke: #18263b;
  stroke-width: 5;
}
.grh-figure > figcaption {
  color: var(--bp-color-text-muted, #334155);
  margin-block-start: .65rem;
  line-height: 1.5;
  font-size: .95em;
}
"#]

structure FigureConfig where
  key : String

instance [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] :
    FromArgs FigureConfig m := ⟨FigureConfig.mk <$> .positional `key .string⟩

/-- Insert one of the figures defined in this module, identified by its stable key. -/
@[block_command]
def _root_.grh_figure : BlockCommandOf FigureConfig := fun cfg => do
  unless (sceneFor cfg.key).isSome do
    throwError "Unknown GRH figure '{cfg.key}'"
  ``(Verso.Doc.Block.other (GRHBlueprint.Diagrams.Block.grhFigure $(quote cfg.key)) #[])

end GRHBlueprint.Diagrams
