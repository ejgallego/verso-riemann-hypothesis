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
  "https://github.com/leanprover/verso-blueprint"@"60a33ff3b41a9cc766e0a1b2d4085e3b1c33ab68"

package GRHBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`weak.verso.blueprint.project, "GRHBlueprint"⟩,
    ⟨`weak.verso.blueprint.policies, "[]"⟩,
    ⟨`weak.verso.blueprint.relationPanels.openOnHover, true⟩,
    -- #614 applies a nonempty template even to our TauCeti declarations.
    -- Use each owning checkout's full git revision (audited by audit_spine.py).
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate, ""⟩]

@[default_target]
lean_lib GRHBlueprint
