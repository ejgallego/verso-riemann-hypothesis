import VersoManual

namespace GRHBlueprint

open Verso Doc
open Verso.Genre Manual

private def comparisonPreviewModule := "grh-comparison-preview.mjs"

/-- Browser resources for attached declarations and the mobile Reader selector. -/
def siteConfig : RenderConfig where
  extraDataFiles := ({} : Std.HashSet DataFile).insert
    ⟨comparisonPreviewModule, (include_str "comparison-preview.mjs").toUTF8⟩
  extraHead := #[
    Lean.Html.element "script"
      #[("type", "module"), ("src", "-verso-data/" ++ comparisonPreviewModule)] .empty,
    Lean.Html.element "style" #[] (.raw r#"
      @media (max-width: 640px) {
        .bp_view_segments .bp_view_segment_status.bp_realization_status_linked {
          white-space: normal;
          text-wrap: balance;
        }
      }
      "#)]

end GRHBlueprint
