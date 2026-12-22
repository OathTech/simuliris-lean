/-
Released under the BSD 3-Clause license as described in LICENSE.
For use by compare.py after building the library.
-/
import Lean
import Simuliris

/-! Non-module import so private definitions and opaque proof terms are visible too.
Each line names a constant followed by the local constants used in its body. -/

open Lean

private def localName (env : Environment) (n : Name) : Bool :=
  if let some i := env.getModuleIdxFor? n then
    (`Simuliris).isPrefixOf env.header.moduleNames[i.toNat]!
  else false

run_meta do
  let env ← getEnv
  let some file ← IO.getEnv "SIMULIRIS_LEAN_REPORT" | throwError "run review/compare.py"
  IO.FS.withFile file .write fun h => do
    for (n, ci) in env.constants do
      if localName env n then
        let body := match ci.value? true with
          | some e => (e.getUsedConstants.filter (localName env)).toList
          | none => []
        h.putStrLn (String.intercalate " " ((n :: body).map (·.toString false)))
