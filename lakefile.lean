import Lake
open Lake DSL

/-
Consumer Blueprint for the community-maintained GRH/RH formalization in the
`./riemann-hypothesis` submodule (`leanprover-community/riemann-hypothesis`).

Every dependency that `riemann-hypothesis` already cached via `lake exe cache get`
is required *by path* from `./riemann-hypothesis/.lake/packages`. Root requirements
shadow GRH's own git requirements, so Lake reuses the prebuilt Mathlib + TauCeti +
GRH stack without cloning or rebuilding it. Never run `lake update` here.
-/
require TauCeti from "./riemann-hypothesis/.lake/packages/TauCeti"
require mathlib from "./riemann-hypothesis/.lake/packages/mathlib"
require plausible from "./riemann-hypothesis/.lake/packages/plausible"
require LeanSearchClient from "./riemann-hypothesis/.lake/packages/LeanSearchClient"
require importGraph from "./riemann-hypothesis/.lake/packages/importGraph"
require proofwidgets from "./riemann-hypothesis/.lake/packages/proofwidgets"
require aesop from "./riemann-hypothesis/.lake/packages/aesop"
require Qq from "./riemann-hypothesis/.lake/packages/Qq"
require batteries from "./riemann-hypothesis/.lake/packages/batteries"
require Cli from "./riemann-hypothesis/.lake/packages/Cli"
require GRH from "./riemann-hypothesis"
-- Merged Visual Refresh (#509) and `feat/realization-display` on Lean `v4.37.0-rc1`.
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint"@"e2e042fc737d5665121fc3e745153616dd0d212c"

package GRHBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`weak.verso.blueprint.project, "GRHBlueprint"⟩,
    ⟨`weak.verso.blueprint.relationPanels.openOnHover, true⟩,
    -- Link GRH declarations to the pinned `leanprover-community/riemann-hypothesis` commit.
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate,
      "https://github.com/leanprover-community/riemann-hypothesis/blob/cebbd89278ddbc159aa0b878fbd4061705b62c22/{repoRelpath}#L{line}-L{endLine}"⟩]

@[default_target]
lean_lib GRHBlueprint
