/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
import Lean
import Simuliris

/-! Follow the logical bodies of the paired declarations, including private
proofs and imported definitions. Report runtime overrides separately. -/

open Lean

private def audit (env : Environment) (roots : Array Name) : IO Unit := do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut findings := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"missing declaration {n}")
    for dep in ci.getUsedConstantsAsSet do
      pending := pending.push dep
    if let .axiomInfo _ := ci then findings := findings.push s!"axiom {n}"
    if ci.isUnsafe then findings := findings.push s!"unsafe {n}"
    if ci.isPartial then findings := findings.push s!"partial {n}"
    if isExtern env n then findings := findings.push s!"extern {n}"
    if let some impl := Compiler.getImplementedBy? env n then
      findings := findings.push s!"implemented_by {n} => {impl}"
  IO.println s!"Lean declarations including roots = {seen.size}, roots = {roots.size}"
  for line in findings.qsort (· < ·) do IO.println line

run_meta do
  let names ← match ← IO.getEnv "SIMULIRIS_REVIEW_ROOTS" with
    | none => pure ["Simuliris.slsls_adequacy"]
    | some file => pure ((← IO.FS.readFile file).trimAscii.toString.splitOn "\n")
  let mut wanted := Std.HashSet.ofList names
  let env ← getEnv
  let mut roots := #[]
  let mut stats : Std.TreeMap String Nat := {}
  for (n, _) in env.constants do
    if wanted.contains (n.toString false) then
      wanted := wanted.erase (n.toString false)
      roots := roots.push n
      let key := toString (← collectAxioms n).toList
      stats := stats.insert key (stats.getD key 0 + 1)
  unless !roots.isEmpty && roots.size == names.length && wanted.isEmpty do
    throwError "found {roots.size} of {names.length} declarations, missing {wanted.toList}"
  for (axs, count) in stats do
    IO.println s!"Axioms {axs}, count = {count}"
  audit env roots
