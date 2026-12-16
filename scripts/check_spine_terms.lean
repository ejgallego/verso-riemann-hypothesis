import Main
import Lean

/-!
Run from the Blueprint root with `./scripts/ro.sh lake env lean scripts/check_spine_terms.lean`.
Check the published graph against the pinned kernel declarations, including every hop of the
documented paths through intermediate declarations.
-/

open Lean Elab Command

namespace SpineTerms

structure Node where
  decl : String
  source : String
  statementUses : Array String
  proofUses : Array String
  nativeRoles : Array String
  adopted : Bool
  axioms : Array String
  deriving FromJson

structure Path where
  «from» : String
  axis : String
  «to» : String
  via : Array String
  deriving FromJson

private def readJson {α : Type} (x : Except String α) : CommandElabM α :=
  match x with
  | .ok value => pure value
  | .error msg => throwError "invalid spine catalog: {msg}"

/-- Constructors supply the fields listed in an inductive's or structure's declaration. -/
private def statementRefs (env : Environment) (ci : ConstantInfo) (hasProof : Bool) : NameSet := Id.run do
  let mut refs := ci.type.getUsedConstantsAsSet
  if let .inductInfo val := ci then
    for name in val.ctors do
      if let some ctor := env.find? name then
        refs := refs ++ ctor.type.getUsedConstantsAsSet
  if !hasProof then
    if let some body := ci.value? (allowOpaque := true) then
      refs := refs ++ body.getUsedConstantsAsSet
  return refs

private def proofRefs (ci : ConstantInfo) : NameSet :=
  ((ci.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}

/-- The first hop uses the selected facet. Each following hop must occur in the helper. -/
private def checkPath (env : Environment) (nodes : Std.TreeMap String Node)
    (source : String) (facet : String) (start : NameSet) (target : String)
    (paths : Array Path) : CommandElabM Bool := do
  let some path := paths.find? (fun p => p.from == source && p.axis == facet && p.to == target)
    | return false
  let some targetNode := nodes.get? target | throwError "unknown target {target}"
  let mut available := start
  let mut prev := source
  for name in path.via.push targetNode.decl do
    let n := name.toName
    unless available.contains n do
      throwError "{source}/{facet} → {target}: {prev} does not reference {name}"
    let some ci := env.find? n | throwError "missing intermediate declaration {name}"
    available := ci.getUsedConstantsAsSet
    prev := name
  return true

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let json ← readJson <| Json.parse (← IO.FS.readFile "scripts/wave1_spine.json")
  let entries ← readJson <| (← readJson <| json.getObjVal? "nodes").getObj?
  let paths : Array Path ← readJson <| json.getObjValAs? (Array Path) "paths"
  let mut nodes : Std.TreeMap String Node := {}
  for (label, value) in entries.toList do
    let row : Node ← readJson <| fromJson? value
    nodes := nodes.insert label row
  let mut edgeCount := 0
  let mut pathCount := 0
  for (label, row) in nodes do
    let name := row.decl.toName
    let some ci := env.find? name | throwError "{label}: missing {name}"
    let some modIdx := env.getModuleIdxFor? name | throwError "{label}: no owner module"
    let some ranges ← findDeclarationRanges? name | throwError "{label}: no declaration range"
    let moduleName := env.header.moduleNames[modIdx.toNat]!
    let source := moduleName.toString.replace "." "/" ++ s!".lean:{ranges.selectionRange.pos.line}"
    unless source == row.source do throwError "{label}: source is {source}, expected {row.source}"
    let ownDoc ← findSimpleDocString? env name (includeBuiltin := false)
    unless ownDoc.isSome == row.adopted do throwError "{label}: own docstring adoption differs"
    let roles ← liftTermElabM do
      if ← Meta.isProp ci.type then return #["statement", "proof"]
      if (← Meta.whnf ci.type) matches .sort .zero then return #["statement"]
      return #["statement", "implementation"]
    unless roles == row.nativeRoles do throwError "{label}: unexpected roles {roles}"
    let axioms := ((← collectAxioms name).map Name.toString).qsort (· < ·)
    unless axioms == row.axioms do throwError "{label}: unexpected axioms {axioms}"
    let hasProof := roles.contains "proof"
    let stmt := statementRefs env ci hasProof
    let proof := if hasProof then proofRefs ci else {}
    for (facet, refs, expected) in #[("statement", stmt, row.statementUses), ("proof", proof, row.proofUses)] do
      for (other, target) in nodes do
        if label == other then continue
        let n := target.decl.toName
        -- A constant used on both axes belongs on the statement.
        let direct := refs.contains n && (facet == "statement" || !(stmt.contains n))
        let through ← checkPath env nodes label facet refs other paths
        if through then pathCount := pathCount + 1
        if direct && through then throwError "{label}/{facet} → {other}: redundant intermediate path"
        unless (direct || through) == expected.contains other do
          throwError "{label}/{facet} → {other}: kernel direct={direct}, via path={through}, catalog={expected.contains other}"
        if direct || through then edgeCount := edgeCount + 1
  unless pathCount == paths.size do throwError "duplicate, self-referential, or unrecognized paths"
  logInfo m!"Verified {nodes.size} declarations and {edgeCount} edges ({pathCount} named intermediate paths)."

end SpineTerms
