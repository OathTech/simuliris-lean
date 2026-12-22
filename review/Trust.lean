/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
import Lean
import Simuliris
import SimulirisTest

/-! Follow the logical bodies of the selected declarations, including private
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

private def namedRoots (env : Environment) (file : String) : CoreM (Array Name) := do
  let lines := (← IO.FS.readFile file).trimAscii
  if lines.isEmpty then throwError "no Lean names in {file}"
  let names := (lines.toString.splitOn "\n").map (·.trimAscii.toString)
  let mut wanted := Std.HashSet.ofList names
  unless wanted.size == names.length do throwError "duplicate Lean name in {file}"
  let mut roots := #[]
  for (n, _) in env.constants do
    if wanted.contains (n.toString false) then
      wanted := wanted.erase (n.toString false)
      roots := roots.push n
  unless wanted.isEmpty do
    throwError "found {roots.size} of {names.length} declarations, missing {wanted.toList}"
  return roots

-- Use the defining module so private proofs and proofs in other namespaces count.
private def projectProofs (env : Environment) : CoreM (Array Name) := do
  let mut roots := #[]
  let mut clients := 0
  for (n, ci) in env.constants do
    if let .thmInfo _ := ci then
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      let isClient := (`SimulirisTest).isPrefixOf mod
      if isClient || (`Simuliris).isPrefixOf mod then
        roots := roots.push n
        if isClient then clients := clients + 1
  unless clients > 0 && clients < roots.size do
    throwError "expected both library and client theorems"
  IO.println s!"Library theorems = {roots.size - clients}, client theorems = {clients}"
  return roots

run_meta do
  let env ← getEnv
  let file? ← IO.getEnv "SIMULIRIS_REVIEW_ROOTS"
  let roots ← match file?, ← IO.getEnv "SIMULIRIS_REVIEW_ALL_PROOFS" with
    | none, none => pure #[``Simuliris.slsls_adequacy]
    | some file, none => namedRoots env file
    | none, some "1" => projectProofs env
    | _, _ => throwError "use either SIMULIRIS_REVIEW_ROOTS=<file> or SIMULIRIS_REVIEW_ALL_PROOFS=1"
  let mut stats : Std.TreeMap String Nat := {}
  for n in roots do
    let key := toString (← collectAxioms n).toList
    stats := stats.insert key (stats.getD key 0 + 1)
  for (axs, count) in stats do
    IO.println s!"Axioms {axs}, count = {count}"
  audit env roots
