module

import all Lean.Util.CollectAxioms
import Lean

open Lean

private def challenge : Name := `conjectures.ErdosSuranyi708.Challenge

/-- Check the private environment. Share the dependency cache across declarations. -/
private def audit (env : Environment) (modules : Array Name) (contract : String)
    (targets : Array Name := #[]) : IO Unit := do
  let mut names : Array Name := #[]
  for (name, info) in env.constants do
    if let some i := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[i.toNat]! then
        -- Lean also emits executable helpers for safe inductive and recursive definitions.
        if info.isUnsafe || info.isPartial then
          let (proof, _, _) ← (Meta.isProp info.type).toIO
            { fileName := "", fileMap := default } { env }
          if proof then throw <| IO.userError s!"kernel replay skips proof {name}"
        names := names.push name
  let footprints := CollectAxioms.runM env do
    names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
  let mut localAxioms : Std.HashMap Name (Array Name) := {}
  for name in names, axs in footprints do
    for ax in axs do
      if ax == `sorryAx && targets.contains name then continue
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"{name} depends on forbidden axiom {ax}"
    localAxioms := localAxioms.insert name axs
  unless targets.isEmpty do
    for name in targets do
      unless localAxioms.contains name && (env.find? name matches some (.thmInfo _)) do
        throw <| IO.userError s!"missing Challenge theorem {name}"
    IO.println s!"Checked {targets.size} Comparator targets in the Challenge."
    return
  let mut seen : NameSet := {}
  for line in contract.splitOn "\n" do
    let fields := line.splitOn " " |>.filter (!·.isEmpty)
    if fields.isEmpty then continue
    let statement := fields.head? == some "statement"
    let name :: expected := (if statement then fields.drop 1 else fields)
      | throw <| IO.userError "missing declaration name"
    let name := name.toName
    let some actual := localAxioms[name]?
      | throw <| IO.userError s!"missing local declaration {name}"
    let some info := env.find? name | throw <| IO.userError s!"unknown declaration {name}"
    unless (if statement then info.isDefinition && info.type.isProp else info matches .thmInfo _) do
      throw <| IO.userError s!"incorrect declaration kind for {name}"
    if seen.contains name then throw <| IO.userError s!"duplicate expectation for {name}"
    seen := seen.insert name
    unless actual == (expected.map String.toName).toArray.qsort Name.lt do
      throw <| IO.userError s!"{name}: expected {expected}, found {actual}"
  if seen.isEmpty then throw <| IO.userError "empty axiom contract"
  IO.println s!"Checked {names.size} local declarations and {seen.size} exact axiom expectations."


public def main (args : List String) : IO Unit := do
  let file :: paths := args | throw <| IO.userError "expected a contract and module paths"
  initSearchPath (← findSysroot)
  let mut modules := #[]
  for path in paths do
    let name := ((path.dropEnd 5).toString.replace "/" ".").toName
    let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext (← IO.FS.readFile path) path)
    if Elab.HeaderSyntax.isModule header then
      let olean ← findOLean name
      for level in [OLeanLevel.server, OLeanLevel.private] do
        let part := level.adjustFileName olean
        unless ← part.pathExists do throw <| IO.userError s!"Incomplete replay: missing {part}"
    modules := modules.push name
  -- Comparator requires identical names. Never import both versions into one environment.
  if modules.contains challenge then
    modules := modules.erase challenge
    let path := (System.FilePath.mk file).withFileName "comparator.json"
    let config ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
    let targets ← IO.ofExcept <| config.getObjValAs? (Array String) "theorem_names"
    let env ← importModules #[{ module := challenge, importAll := true }] {}
    audit env #[challenge] "" (targets.map String.toName)
  let env ← importModules (modules.map fun m => { module := m, importAll := true }) {}
  if (env.getModuleIdx? challenge).isSome then
    throw <| IO.userError "Proofs must not import the Comparator Challenge."
  audit env modules (← IO.FS.readFile file)
