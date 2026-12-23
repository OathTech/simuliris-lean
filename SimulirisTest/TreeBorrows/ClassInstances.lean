module

import Simuliris.TreeBorrows.ClassInstances
import SimulirisTest.InferOutputs

namespace Simuliris.TreeBorrows.Test
open BorLang
open scoped Simuliris.Test

variable (P : Prog) (σ : State) (r r' : Result) (v : Value) (l : Loc) (t : Tag) (T : Nat)

-- Solving the first goal needs evidence for the left operand. Leave its sibling alone.
example (a : Expr) (R : Prop) (hr : R) (ha : Simuliris.toVal (Λ := borLang) a = some r) :
    SubRedexesAreValues (Λ := borLang) (.write a (ofResult r')) ∧ R := by
  constructor
  fail_if_success (clear ha; solve_sub_redexes_are_values)
  solve_sub_redexes_are_values
  exact hr

example (a : Expr) (ha : toResult a = some r) :
    SubRedexesAreValues (Λ := borLang) (.write a (ofResult r')) := by
  solve_sub_redexes_are_values

-- A fact about a different expression may not be used to choose the missing operand.
open Lean Meta Elab Tactic Qq in
example (a : TreeBorrows.Expr) (r : Result) (ha : toResult a = some r) : toResult a = some r := by
  run_tac withMainContext do
    let e ← mkFreshExprMVarQ q(TreeBorrows.Expr)
    let redex := q(TreeBorrows.Expr.write $e (.val []))
    let expected := q(SubRedexesAreValues (Λ := borLang) $redex)
    let g ← mkFreshExprSyntheticOpaqueMVar expected
    let gs ← observing? (withoutRecover <| Tactic.run g.mvarId! solveSubRedexesAreValues)
    if gs.isSome then
      throwError "inferred a missing operand as {← instantiateMVars e}"
  exact ha

example (R : Prop) (h : R) :
    SafeImplies (Λ := borLang) False P (.case_ (.place l t T) []) σ ∧ R := by
  constructor
  prove_safe_implies
  exact h

example (x : Binder) (e : Expr) : PureExec (Λ := borLang) True 1
    (.let_ x (ofResult r) e) (subst' x (ofResult r) e) := inferInstance

example (i : Int) (s : Scalar) :
    PureExec (Λ := borLang) (0 ≤ i ∧ v[i.toNat]? = some s) 1
      (.proj (.val v) tb(#[i])) tb(#[s]) := inferInstance

example (i : Int) (el : List Expr) (e : Expr) :
    PureExec (Λ := borLang) (0 ≤ i ∧ el[i.toNat]? = some e) 1 (.case_ tb(#[i]) el) e :=
  inferInstance

example (a b : Expr) : PureExec (Λ := borLang) True 1 (.while_ a b)
    tb(if: ~a then (~b ;; while: ~a do ~b od) else #[☠]) := by
  fail_if_success infer_instance
  exact pure_while a b

example : SafeImplies (Λ := borLang) (∃ x y, r = .val [x] ∧ r' = .val [y] ∧
    (ScalarEq σ.shp x y ∨ ScalarNeq x y)) P (.binOp .eq (ofResult r) (ofResult r')) σ := by
  fail_if_success
    have bad : PureExec (Λ := borLang) True 1
        (.binOp .eq tb(#[.ptr l t]) tb(#[.ptr l t])) tb(#[.int 1]) := by infer_instance
  infer_instance

example : SafeImplies (Λ := borLang) (v.length = T)
    P (.write (.place l t T) (.val v)) σ := inferInstance

example : SafeImplies (Λ := borLang) False P (.write (.val v) (.place l t T)) σ :=
  inferInstance

example : SafeImplies (Λ := borLang) (T > 0) P (.alloc T) σ := by infer_outputs

example : SafeImplies (Λ := borLang) (T > 0 ∧ σ.strs[freshBlock σ.shp]? = none)
    P (.alloc T) σ := inferInstance

example : SafeImplies (Λ := borLang) ((∀ i : Nat, i < v.length → l +ₗ i ∈ GMap.dom σ.shp) ∧
    (TreesContain t σ.strs l.1 ∧
      (applyWithinTrees (memoryAccess .write σ.scs t (l.2, v.length)) l.1 σ.strs).isSome ∨
      T = 0) ∧ v.length = T)
    P (.write (.place l t T) (.val v)) σ := by infer_outputs

example : SafeImplies (Λ := borLang) (∃ c, v = [.callId c] ∧ c ∈ σ.scs ∧
    (treesAccessAllProtectedInitialized σ.scs c σ.strs).isSome)
    P (.endCall (.val v)) σ := by infer_outputs

-- Use the source safety instance to get both tree changes for an effective retag.
theorem retagInThread (pool : TPool borLang) (π : Nat) (K : Ectx) (c : CallId)
    (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (hs : PoolSafe (Λ := borLang) P pool σ)
    (ht : pool[π]? = some (fill K (.retag tb(#[.ptr l t]) tb(#[.callId c]) pk im T rk)))
    (he : retagPerm pk im rk ≠ none) :
    c ∈ σ.scs ∧ TreesContain t σ.strs l.1 ∧ ∃ a b, ¬TreesContain σ.snp σ.strs l.1 ∧
      applyWithinTrees (createChild σ.scs t σ.snp pk im rk c) l.1 σ.strs = some a ∧
      applyWithinTrees (memoryAccess .read σ.scs σ.snp (l.2, T)) l.1 a = some b := by
  have hi : SafeImplies (Λ := borLang)
      (∃ c' ot l', [Scalar.ptr l t] = [.ptr l' ot] ∧ [Scalar.callId c] = [.callId c'] ∧
        c' ∈ σ.scs ∧ TreesContain ot σ.strs l'.1 ∧ (retagPerm pk im rk = none ∨
        ∃ a b, ¬TreesContain σ.snp σ.strs l'.1 ∧
          applyWithinTrees (createChild σ.scs ot σ.snp pk im rk c') l'.1 σ.strs = some a ∧
          applyWithinTrees (memoryAccess .read σ.scs σ.snp (l'.2, T)) l'.1 a = some b))
      P (.retag tb(#[.ptr l t]) tb(#[.callId c]) pk im T rk) σ := by infer_outputs
  obtain ⟨c', t', l', h₁, h₂, hc, hp, hr⟩ := pool_safe_implies (Λ := borLang) (K := K) (hi := hi)
    (e := .retag tb(#[.ptr l t]) tb(#[.callId c]) pk im T rk) hs ht
  cases h₁
  cases h₂
  exact ⟨hc, hp, hr.resolve_left he⟩

#print axioms safe_implies_alloc_strong
#print axioms safe_implies_retag
#print axioms safe_implies_endcall
#print axioms pure_iota_result
#print axioms pure_offset
#print axioms pure_proj
#print axioms pure_case
#print axioms pure_while
#print axioms language_to_val_eq
#print axioms safe_implies_eq
#print axioms irred_proj
#print axioms safe_implies_call
#print axioms safe_implies_endcall_result_weak
#print axioms safe_implies_copy_place
#print axioms safe_implies_write
#print axioms safe_implies_free
#print axioms safe_implies_retag_result_weak
#print axioms retagInThread

end Simuliris.TreeBorrows.Test
