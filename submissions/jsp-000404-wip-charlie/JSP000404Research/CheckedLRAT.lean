import Mathlib.Tactic.Sat.FromLRAT

/-!
# LRAT reconstruction with individually kernel-checked clause theorems

Mathlib's proof-step constructor is reused unchanged. Each derived clause is submitted
to the kernel before later steps refer to it, avoiding one large expanded proof DAG.
No checker result, solver result, or generated declaration is accepted as an axiom.

The underlying LRAT proof reconstruction is Mario Carneiro's Mathlib implementation
(`Mathlib.Tactic.Sat.FromLRAT`, Apache 2.0). Formula-tree abbreviations and synchronous
declaration submission here control memory use. Diagnostic progress is also appended
to the project's ignored `artifacts/checked-lrat-progress.log`.
-/

open Lean Elab Term Command

namespace JSP000404Research.CheckedLRAT

open Mathlib.Tactic.Sat

private def progress (message : String) : IO Unit := do
  IO.FS.withFile "artifacts/checked-lrat-progress.log" .append fun handle => do
    handle.putStrLn message
    handle.flush
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

-- Abbreviate every subtree, so each projection proof mentions only a bounded
-- number of constants instead of repeating an entire large formula.
private partial def declareTree (base : Name) (clauses : Array (Array Int))
    (start stop : Nat) : MetaM Expr := do
  let name := base ++ Name.mkSimple s!"node_{start}_{stop}"
  let value ← if stop - start == 1 then
    pure <| mkApp (mkConst ``_root_.Sat.Fmla.one) (buildClause clauses[start]!)
  else do
    let mid := start + (stop - start) / 2
    let left ← declareTree base clauses start mid
    let right ← declareTree base clauses mid stop
    pure <| mkApp2 (mkConst ``_root_.Sat.Fmla.and) left right
  addDecl <| Declaration.defnDecl {
    name := name, levelParams := [], type := mkConst ``_root_.Sat.Fmla,
    value := value, hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1),
    safety := DefinitionSafety.safe }
  return Lean.mkConst name

private partial def declareInitial (base : Name) (clauses : Array (Array Int))
    (formula : Expr) (start stop : Nat) (proof : Expr)
    (db : Std.HashMap Nat Clause) : MetaM (Std.HashMap Nat Clause) := do
  if stop - start == 1 then
    let clause := buildClause clauses[start]!
    let name := base ++ Name.mkSimple s!"initial_{start + 1}"
    addDecl <| Declaration.thmDecl {
      name := name, levelParams := [],
      type := mkApp2 (mkConst ``_root_.Sat.Fmla.proof) formula clause,
      value := mkApp3 (mkConst ``_root_.Sat.Fmla.proof_of_subsumes) formula clause proof }
    return db.insert (start + 1) {
      lits := clauses[start]!, expr := clause, proof := Lean.mkConst name }
  let mid := start + (stop - start) / 2
  let left := Lean.mkConst (base ++ Name.mkSimple s!"node_{start}_{mid}")
  let right := Lean.mkConst (base ++ Name.mkSimple s!"node_{mid}_{stop}")
  let leftName := base ++ Name.mkSimple s!"projection_{start}_{mid}"
  let rightName := base ++ Name.mkSimple s!"projection_{mid}_{stop}"
  addDecl <| Declaration.thmDecl {
    name := leftName, levelParams := [],
    type := mkApp2 (mkConst ``_root_.Sat.Fmla.subsumes) formula left,
    value := mkApp4 (mkConst ``_root_.Sat.Fmla.subsumes_left) formula left right proof }
  addDecl <| Declaration.thmDecl {
    name := rightName, levelParams := [],
    type := mkApp2 (mkConst ``_root_.Sat.Fmla.subsumes) formula right,
    value := mkApp4 (mkConst ``_root_.Sat.Fmla.subsumes_right) formula left right proof }
  let db ← declareInitial base clauses formula start mid (Lean.mkConst leftName) db
  declareInitial base clauses formula mid stop (Lean.mkConst rightName) db

private def reconstruct (name : Name) (cnf lrat : String) : MetaM Unit :=
    withOptions (fun options => options.setBool `Elab.async false) do
  progress "Synchronous kernel reconstruction"
  let .success _ (_, clauses) := Parser.parseDimacs ⟨_, cnf.startPos⟩
    | throwError "Cannot parse CNF"
  if clauses.isEmpty then throwError "Empty initial CNF is unsupported"
  progress s!"Parsed {clauses.size} initial clauses"
  let expanded ← declareTree name clauses 0 clauses.size
  let formulaName := name ++ `formula
  addDecl <| Declaration.defnDecl {
    name := formulaName, levelParams := [], type := mkConst ``_root_.Sat.Fmla,
    value := expanded, hints := ReducibilityHints.regular (getMaxHeight (← getEnv) expanded + 1),
    safety := DefinitionSafety.safe }
  let formula := Lean.mkConst formulaName
  progress "Declared formula tree"
  let .success _ steps := Parser.parseLRAT ⟨_, lrat.startPos⟩
    | throwError "Cannot parse LRAT"
  progress s!"Parsed {steps.size} LRAT actions"
  let initial := mkApp (mkConst ``_root_.Sat.Fmla.subsumes_self) formula
  let mut db ← declareInitial name clauses formula 0 clauses.size initial {}
  progress "Kernel checked initial projections"
  let mut count : Nat := 0
  for step in steps do
    match step with
    | .del ids => db := ids.foldl (fun acc i ↦ acc.erase i) db
    | .add i literals hints =>
      let clause := buildClause literals
      let .ok proof := buildProofStep db literals hints formula clause
        | throwError "Invalid RUP step {i}"
      let stepName := name ++ Name.mkSimple s!"step_{i}"
      addDecl <| Declaration.thmDecl {
        name := stepName, levelParams := [],
        type := mkApp2 (mkConst ``_root_.Sat.Fmla.proof) formula clause,
        value := proof }
      count := count + 1
      if count % 2000 == 0 then progress s!"Kernel checked {count} RUP clauses"
      if literals.isEmpty then
        addDecl <| Declaration.thmDecl {
          name := name, levelParams := [],
          type := mkApp2 (mkConst ``_root_.Sat.Fmla.proof) formula clause,
          value := mkConst stepName }
        return
      db := db.insert i { lits := literals, expr := clause, proof := mkConst stepName }
  throwError "LRAT did not derive the empty clause"

elab "checked_lrat " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    progress "Reading CNF string"
    let c ← unsafe evalTerm String (mkConst ``String) cnf
    progress "Reading LRAT string"
    let p ← unsafe evalTerm String (mkConst ``String) lrat
    progress "Starting kernel reconstruction"
    reconstruct name c p

elab "checked_lrat_files " n:ident ppSpace cnf:str ppSpace lrat:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let c ← IO.FS.readFile cnf.getString
    let p ← IO.FS.readFile lrat.getString
    progress "Read certificate files; starting kernel reconstruction"
    reconstruct name c p

end JSP000404Research.CheckedLRAT
