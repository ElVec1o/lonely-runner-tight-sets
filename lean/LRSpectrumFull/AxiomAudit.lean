import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelyNPSearch

/-!
# Axiom audit restricted to the three modules of this repository

This is the audit file of the archive (version 1.2.1) with the module list cut to LonelyNP, LonelyNPWindow and
LonelyNPSearch. It has not been compiled in this layout.

A checked assertion, not a printout.  For each listed module this file takes every
theorem declared in that module and asks the kernel which axioms it depends on
(`Lean.collectAxioms`).  The file FAILS TO COMPILE if any theorem depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound` (in particular on `sorryAx`
or on any `native_decide` axiom).  Compiling it without errors is the audit.
Run it from the Lean project root with `lake env lean LRSpectrumFull/AxiomAudit.lean`
after building the listed modules; the summary lines list the number of theorems
checked per module.
-/

open Lean Elab Command

namespace AxiomAudit

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def auditModule (m : Name) : CoreM String := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == m)
    | throwError "module {m} is not imported"
  let md := env.header.moduleData[idx]!
  let mut cnt := 0
  for n in md.constNames do
    if let some ci := env.find? n then
      if ci.isTheorem then
        cnt := cnt + 1
        let ax ← collectAxioms n
        for a in ax do
          unless standard.contains a do
            throwError "AXIOM AUDIT FAILED: {n} depends on {a}"
  return s!"{m}: {cnt} theorems checked, only standard axioms"

end AxiomAudit

#eval show CoreM Unit from do
  let mods : List Name := [`LRSpectrumFull.LonelyNP, `LRSpectrumFull.LonelyNPWindow, `LRSpectrumFull.LonelyNPSearch]
  for m in mods do
    IO.println (← AxiomAudit.auditModule m)
