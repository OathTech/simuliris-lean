/-
Released under the BSD 3-Clause license as described in LICENSE.
For use by compare.py after building the library.
-/
import Lean
import Simuliris

/-! Non-module import so private definitions and opaque proof terms are visible too.
Each line names a constant followed by the local constants used in its body.
An initial ! marks a theorem or an opaque declaration.
Lines beginning with @ give program syntax on request, before normalization. -/

open Lean

private def localName (env : Environment) (n : Name) : Bool :=
  if let some i := env.getModuleIdxFor? n then
    (`Simuliris).isPrefixOf env.header.moduleNames[i.toNat]!
  else false

private def encode : Expr → Except String Json
  | .const n _ => pure (.str (n.toString false))
  | .bvar i => pure (.str s!"#{i + 1}")
  | .lit (.natVal n) => pure (toJson n)
  | .lit (.strVal s) => pure (.arr #[.str "string", .str s])
  | .mdata _ e => encode e
  | .lam _ _ b _ => do return .arr #[.str "fun", ← encode b]
  | .letE _ _ v b _ => do return .arr #[.str "let", ← encode v, ← encode b]
  | .app f x => do
    unless f.getAppFn.isConst do throw s!"unsupported program head {f.getAppFn}"
    let args ← match ← encode f with
      | .arr args => pure args
      | other => pure #[other]
    return .arr (args.push (← encode x))
  | e => throw s!"unsupported program term {e}"

run_meta do
  let env ← getEnv
  let some file ← IO.getEnv "SIMULIRIS_LEAN_REPORT" | throwError "run review/compare.py"
  let some programs ← IO.getEnv "SIMULIRIS_REVIEW_PROGRAMS" | throwError "run review/compare.py"
  let wanted := Std.HashSet.ofList (programs.splitOn " ")
  IO.FS.withFile file .write fun h => do
    for (n, ci) in env.constants do
      if localName env n then
        let body := match ci.value? true with
          | some e => (e.getUsedConstants.filter (localName env)).toList
          | none => []
        if (`Rocq.simuliris).isPrefixOf n then
          let key := ((n.toString false).dropPrefix "Rocq.").toString
          if wanted.contains key then
            let [target] := body | throw <| IO.userError s!"ambiguous alias {n}"
            let some e := (env.find? target).bind (·.value? true)
              | throw <| IO.userError s!"missing {target}"
            match encode e with
            | .error msg => throw <| IO.userError s!"{target}: {msg}"
            | .ok tree => h.putStrLn s!"@{key}\t{tree.compress}"
        let mark := match ci with
          | .opaqueInfo _ | .thmInfo _ => "!"
          | _ => ""
        h.putStrLn (mark ++ String.intercalate " " ((n :: body).map (·.toString false)))
