import VersoManual

namespace GRHBlueprint

open Verso Doc
open Verso.Genre Manual

private def comparisonPreviewModule := "grh-comparison-preview.mjs"

/-- Render adopted Markdown in comparisons and wrap long inline code on narrow screens. -/
def siteConfig : RenderConfig where
  extraDataFiles := ({} : Std.HashSet DataFile).insert
    ⟨comparisonPreviewModule, (include_str "comparison-preview.mjs").toUTF8⟩
  extraHead := #[
    Lean.Html.element "script"
      #[("type", "module"), ("src", "-verso-data/" ++ comparisonPreviewModule)] .empty,
    Lean.Html.element "style" #[] (.raw r#"
      .bp_wrapper .bp_content code, .bp_comparison_side_body .bp_content code {
        white-space: pre-wrap;
        overflow-wrap: anywhere;
      }
      @media (max-width: 640px) {
        p a, li a, p code { overflow-wrap: anywhere; }
      }
      "#),
    Lean.Html.element "link" #[("rel", "icon"), ("href", "data:,")] .empty]

end GRHBlueprint
