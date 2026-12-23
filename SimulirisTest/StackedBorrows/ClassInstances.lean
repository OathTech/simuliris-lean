module

import Simuliris.StackedBorrows.ClassInstances

public meta import Lean.Elab.Tactic
public meta import Iris.ProofMode.SynthInstance

namespace Simuliris.StackedBorrows.Test
open BorLang

open Lean Meta Elab Tactic in

-- Synthesize the fact before comparing it to the expected type. Under a
-- quantifier its metavariable is created outside the program and state.
local elab "infer_fact" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← goal.getType
  let fact ← mkFreshExprMVar (mkSort .zero)
  let query ← forallTelescope type fun xs ty => do
    unless ty.isAppOf ``SafeImplies do throwError "expected SafeImplies"
    let args := ty.getAppArgs.set! 1 fact
    mkForallFVars xs (mkAppN ty.getAppFn args)
  let (pr, gs) ← Iris.ProofMode.synthInstance query
  unless gs.isEmpty do throwError "unexpected pending goals"
  unless ← isDefEq (← inferType pr) type do
    throwError "wrong safety fact {← inferType pr}"
  goal.assign pr
  replaceMainGoal []

variable (P : Prog) (σ : State) (r r' : Result) (v : Value) (l : Loc) (t : Tag) (T : Ty)

example (R : Prop) (h : R) :
    SafeImplies (Λ := borLang) False P (.case_ (.place l t T) []) σ ∧ R := by
  constructor
  prove_safe_implies
  exact h

example (x : Binder) (e : Expr) : PureExec (Λ := borLang) True 1
    (.let_ x (ofResult r) e) (subst' x (ofResult r) e) := inferInstance

example (i : Int) (s : Scalar) :
    PureExec (Λ := borLang) (0 ≤ i ∧ v[i.toNat]? = some s) 1
      (.proj (.val v) sb(#[i])) sb(#[s]) := inferInstance

example (i : Int) (el : List Expr) (e : Expr) :
    PureExec (Λ := borLang) (0 ≤ i ∧ el[i.toNat]? = some e) 1 (.case_ sb(#[i]) el) e :=
  inferInstance

example (a b : Expr) : PureExec (Λ := borLang) True 1 (.while_ a b)
    sb(if: ~a then (~b ;; while: ~a do ~b od) else #[☠]) := by
  fail_if_success infer_instance
  exact pure_while a b

example : SafeImplies (Λ := borLang) (∃ x y, r = .val [x] ∧ r' = .val [y] ∧
    (ScalarEq σ.shp x y ∨ ScalarNeq x y)) P (.binOp .eq (ofResult r) (ofResult r')) σ := by
  fail_if_success
    have bad : PureExec (Λ := borLang) True 1
        (.binOp .eq sb(#[.ptr l t]) sb(#[.ptr l t])) sb(#[.int 1]) := by infer_instance
  infer_instance

example : SafeImplies (Λ := borLang) (v.length = tsize T)
    P (.write (.place l t T) (.val v)) σ := inferInstance

example : SafeImplies (Λ := borLang) False P (.write (.val v) (.place l t T)) σ :=
  inferInstance

example : SafeImplies (Λ := borLang) ((∃ w, readMem l (tsize T) σ.shp = some w ∧
    (memoryRead σ.sst σ.scs l t (tsize T)).isSome) ∨ memoryRead σ.sst σ.scs l t (tsize T) = none)
    P (.copy (.place l t T)) σ := inferInstance

-- As at steps_opt.v:205, a source retag under a context yields both facts.
theorem retagInThread (pool : TPool borLang) (π : Nat) (K : Ectx) (c : CallId)
    (pk : PointerKind) (rk : RetagKind)
    (hs : PoolSafe (Λ := borLang) P pool σ)
    (ht : pool[π]? = some (fill K (.retag sb(#[.ptr l t]) sb(#[.callId c]) pk T rk))) :
    c ∈ σ.scs ∧ (retag σ.sst σ.snp σ.scs c l t rk pk T).isSome := by
  have hi : SafeImplies (Λ := borLang)
      (∃ c' ot l', [Scalar.ptr l t] = [.ptr l' ot] ∧ [Scalar.callId c] = [.callId c'] ∧
        c' ∈ σ.scs ∧ (retag σ.sst σ.snp σ.scs c' l' ot rk pk T).isSome)
      P (.retag sb(#[.ptr l t]) sb(#[.callId c]) pk T rk) σ := by infer_fact
  obtain ⟨c', t', l', h₁, h₂, hc, hr⟩ := pool_safe_implies (Λ := borLang) (K := K) (hi := hi)
    (e := .retag sb(#[.ptr l t]) sb(#[.callId c]) pk T rk) hs ht
  cases h₁
  cases h₂
  exact ⟨hc, hr⟩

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
#print axioms safe_implies_retag_weak_result
#print axioms retagInThread

end Simuliris.StackedBorrows.Test
