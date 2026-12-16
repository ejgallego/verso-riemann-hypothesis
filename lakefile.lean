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
require «literature-links» from "./riemann-hypothesis/.lake/packages/literature-links"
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
-- Card panels and realization views on Lean v4.37.0-rc2 (VBP #614).
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint"@"07359ea57e5a0bc81c824b3005bab5c135448476"

package GRHBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`weak.verso.blueprint.project, "GRHBlueprint"⟩,
    ⟨`weak.verso.blueprint.policies, "[]"⟩,
    ⟨`weak.verso.blueprint.relationPanels.openOnHover, true⟩,
    -- Link GRH declarations to the pinned `leanprover-community/riemann-hypothesis` commit.
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate,
      "https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/{repoRelpath}#L{line}-L{endLine}"⟩]

@[default_target]
lean_lib GRHBlueprint
