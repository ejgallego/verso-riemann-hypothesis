import VersoBlueprint.Vbp

/-- Evaluate the audit's VBP queries on one parsed manifest, using the same plans as `vbp query`. -/
def main (args : List String) : IO Unit := do
  let [site] := args | throw <| IO.userError "expected one site directory"
  let input ← (← IO.getStdin).getLine
  let queries : List (List String) ← IO.ofExcept <| Lean.Json.parse input >>= Lean.fromJson?
  let manifest ← VersoBlueprint.Vbp.readManifestForQuery site
  for query in queries do
    let some plan ← IO.ofExcept (VersoBlueprint.Vbp.parseQueryPlan query)
      | throw <| IO.userError s!"expected a manifest query: {query}"
    IO.println (plan.run manifest).compress
