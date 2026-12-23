module

import Simuliris.SimuLang.ClassInstances
import SimulirisTest.InferOutputs

namespace Simuliris.SimuLang.Test
open SimpLang
open scoped Simuliris.Test

-- Solving the first goal needs evidence for the left operand. Leave its sibling alone.
example (a : Expr) (v : Val) (R : Prop) (hr : R) (ha : Simuliris.toVal (Λ := simpLang) a = some v) :
    SubRedexesAreValues (Λ := simpLang) (.pair a (.val v)) ∧ R := by
  constructor
  fail_if_success (clear ha; solve_sub_redexes_are_values)
  solve_sub_redexes_are_values
  exact hr

example (a : Expr) (v : Val) (ha : SimpLang.toVal a = some v) :
    SubRedexesAreValues (Λ := simpLang) (.pair a (.val v)) := by
  solve_sub_redexes_are_values

-- An unrelated concrete order must not be inferred for a caller's hole.
open Lean Meta Elab Tactic Qq in
example (h : Order.sc ≠ Order.na2) : Order.sc ≠ Order.na2 := by
  run_tac withMainContext do
    let o ← mkFreshExprMVarQ q(Order)
    let constraint := q(Stdpp.TCFastDone ($o ≠ Order.na2))
    if (← observing? (Iris.ProofMode.synthInstance constraint)).isSome then
      throwError "discharged an unknown order constraint with {← instantiateMVars o}"
  exact h

variable (σ : State) (v w : Val) (P : SimpLang.Prog) (o : Order)

example : SafeImplies (Λ := simpLang) (∃ l, v = .lit (.loc l)) P (.load o (.val v)) σ := by
  infer_outputs

example (h : o ≠ .na2) : SafeImplies (Λ := simpLang)
    (∃ l w n, v = .lit (.loc l) ∧ σ.heap[l]? = some (.read n, w)) P (.load o (.val v)) σ := by
  infer_outputs

-- Ordinary typeclass search has no proof-mode assumption tactic.
example (ho : o ≠ .na2) (T : TPool simpLang) (π : Nat) (K : Ectx)
    (hs : PoolSafe (Λ := simpLang) P T σ) (hl : T[π]? = some (fill K (.load o (.val v)))) :
    ∃ l w n, v = .lit (.loc l) ∧ σ.heap[l]? = some (.read n, w) := by
  letI : Stdpp.TCFastDone (o ≠ .na2) := ⟨ho⟩
  exact pool_safe_implies (Λ := simpLang) (e := .load o (.val v)) (K := K) hs hl

example (h : Order.na2 ≠ o) : SafeImplies (Λ := simpLang)
    (∃ l w, v = .lit (.loc l) ∧ σ.heap[l]? = some (.read 0, w)) P (.store o (.val v) (.val w)) σ := by
  infer_outputs

example : SafeImplies (Λ := simpLang)
    (∃ l w n, v = .lit (.loc l) ∧ σ.heap[l]? = some (.read (n + 1), w))
    P (.load .na2 (.val v)) σ := by
  infer_outputs

example : ∀ p s, SafeImplies (Λ := simpLang)
    (∃ l, v = .lit (.loc l)) p (.load .na1 (.val v)) s := by
  infer_outputs

example : ∀ p s, SafeImplies (Λ := simpLang)
    (∃ l, v = .lit (.loc l)) p (.store .na2 (.val v) (.val w)) s := by
  infer_outputs

example : ∀ p s, SafeImplies (Λ := simpLang)
    (∃ l n, v = .lit (.loc l) ∧ w = .lit (.int n) ∧ 0 < n ∧ blockIsDyn l.block)
    p (.freeN (.val w) (.val v)) s := by
  infer_outputs

example : ∀ p s, SafeImplies (Λ := simpLang)
    ((∃ n, v = .lit (.int n)) ∧ ∃ n, w = .lit (.int n) ∧ n ≠ 0)
    p (.binOp .quot (.val v) (.val w)) s := by
  infer_outputs

example : PureExec (Λ := simpLang) (ValsCompareSafe v w) 1 (.binOp .eq (.val v) (.val w))
    (.val (.lit (.bool (decide (v = w))))) := by
  infer_outputs

example (c b : Expr) : PureExec (Λ := simpLang) True 1 (.while_ c b)
    (.ite c (b ;; .while_ c b) (.val (.lit .unit))) := by
  fail_if_success infer_outputs
  exact pure_while c b

-- The source-side global rule consumes exactly this consequence of pool safety.
example (x : Ident) (T : TPool simpLang) (π : Nat) (K : Ectx)
    (hs : PoolSafe (Λ := simpLang) P T σ) (hl : T[π]? = some (fill K (.globalVar x))) :
    x ∈ σ.globals :=
  pool_safe_implies (Λ := simpLang) (e := .globalVar x) (K := K) hs hl

example (e : Expr) : e = e := by
  fail_if_success
    have bad : SafeImplies (Λ := simpLang) False P e σ := by infer_outputs
  rfl

#print axioms language_to_val_eq
#print axioms irred_unless_match
#print axioms safe_implies_quot
#print axioms safe_implies_lt
#print axioms safe_implies_eq
#print axioms safe_implies_offset
#print axioms safe_implies_loadScNa1
#print axioms safe_implies_store_weak
#print axioms safe_implies_freeN_weak
#print axioms pure_unop
#print axioms pure_binop
#print axioms pure_eqop
#print axioms pure_while
#print axioms pure_match_inr

end Simuliris.SimuLang.Test
