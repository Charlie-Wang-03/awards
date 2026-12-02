import JSP000404Research

import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

-- collectAxioms is the same transitive collector used by #print axioms.
-- Select by defining module, so private declarations are included too.
-- Dependencies in Mathlib/Lean are followed by collectAxioms, not omitted.
run_cmd do
  let env ← getEnv
  -- Avoid buffering hundreds of thousands of lines in run_cmd's captured stdout.
  let output ← liftIO <| IO.FS.Handle.mk "artifacts/thirteen-closure-axioms.tsv" .write
  let progress ← liftIO <| IO.FS.Handle.mk "artifacts/thirteen-closure-audit-progress.log" .write
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules := 0
  let mut declarations := 0
  let mut failures : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    let modText := modName.toString
    if modText == "JSP000404Research" ||
        modText.startsWith "JSP000404Research." ||
        modText.startsWith "JSP404." ||
        modText.startsWith "Jsp000404." then
      modules := modules + 1
      let data := env.header.moduleData[i]!
      for name in data.constNames do
        declarations := declarations + 1
        if ((env.setExporting false).find? name).isNone then
          throwError "Declaration unavailable to the audit: {name}"
        let axs ← liftCoreM <| Lean.collectAxioms name
        liftIO <| output.putStrLn s!"AXIOMS\t{modName}\t{name}\t{axs}"
        if axs.any (fun ax => !allowed.contains ax) then
          failures := failures.push name
        if declarations % 1000 == 0 then
          liftIO <| output.flush
          liftIO <| progress.putStrLn s!"modules={modules} declarations={declarations} current={modName}"
          liftIO <| progress.flush
  liftIO <| output.flush
  liftIO <| IO.println s!"AUDIT_COUNTS modules={modules} declarations={declarations} failures={failures.size}"
  if modules == 0 || declarations == 0 then
    throwError "Empty audit: no research declarations were inspected"
  if !failures.isEmpty then
    throwError "Unexpected transitive axioms in {failures.size} declarations: {failures}"
  logInfo "AXIOM_AUDIT_PASS for the imported research closure only; the original all-N lower theorem is absent"

#check JSP000404Research.ThirteenPhase.card_le_eighty_of_coherent_rows
#check JSP000404Research.planar_card_le_eighty_of_strict_angles
#check JSP000404Research.original_lower_three_through_one_sixty
#check JSP000404Research.original_problem_three_through_one_sixty
#check JSP000404Research.geometric_alpha_eq_three_through_one_sixty
