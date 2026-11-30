import Lake
open Lake DSL

/-
Consumer Blueprint for the community-maintained GRH/RH formalization in
`../riemann-hypothesis` (`leanprover-community/riemann-hypothesis`).

Every dependency that `riemann-hypothesis` already cached is required *by path*
from `../riemann-hypothesis/.lake/packages`. Root requirements shadow GRH's own
git requirements, so Lake reuses the prebuilt Mathlib + TauCeti + GRH stack
without cloning or rebuilding it. Never run `lake update` here.
-/
require TauCeti from "../riemann-hypothesis/.lake/packages/TauCeti"
require mathlib from "../riemann-hypothesis/.lake/packages/mathlib"
require plausible from "../riemann-hypothesis/.lake/packages/plausible"
require LeanSearchClient from "../riemann-hypothesis/.lake/packages/LeanSearchClient"
require importGraph from "../riemann-hypothesis/.lake/packages/importGraph"
require proofwidgets from "../riemann-hypothesis/.lake/packages/proofwidgets"
require aesop from "../riemann-hypothesis/.lake/packages/aesop"
require Qq from "../riemann-hypothesis/.lake/packages/Qq"
require batteries from "../riemann-hypothesis/.lake/packages/batteries"
require Cli from "../riemann-hypothesis/.lake/packages/Cli"
require GRH from "../riemann-hypothesis"
-- Isolated local checkout of VersoBlueprint on `v4.37.0-rc1`
-- (`feat/visual-design` @ `10d73124`, stacked on `origin/feat/translation-realizations` @ `06583a09`).
require lean_vir from ".vbp-437/.lake/packages/lean_vir"
require subverso from ".vbp-437/.lake/packages/subverso"
require «verso-slides» from ".vbp-437/.lake/packages/verso-slides"
require verso from ".vbp-437/.lake/packages/verso"
require illuminate from ".vbp-437/.lake/packages/illuminate"
require MD4Lean from ".vbp-437/.lake/packages/MD4Lean"
require VersoBlueprint from ".vbp-437"

package GRHBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`weak.verso.blueprint.project, "GRHBlueprint"⟩,
    -- Link GRH declarations to the pinned `leanprover-community/riemann-hypothesis` commit.
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate,
      "https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/{repoRelpath}#L{line}-L{endLine}"⟩]

@[default_target]
lean_lib GRHBlueprint
