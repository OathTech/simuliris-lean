module

import Simuliris.SimuLang.Wf

open Simuliris Simuliris.SimuLang Simuliris.SimuLang.SimpLang

-- Select the second occurrence, even under a fork. The other copy stays put.
example (e e' : Expr) :
    fillCtx [.pairR e, .fork] e = .fork (.pair e e) ∧
    fillCtx [.pairR e, .fork] e' = .fork (.pair e e') := ⟨rfl, rfl⟩

example (H : ExprHead → Prop) (e e' : Expr) (h : GenExprWf H (.fork (.pair e e)))
    (h' : GenExprWf H e') : GenExprWf H (.fork (.pair e e')) := by
  have hc := ((expr_genCtxWf_fill H e [.pairR e, .fork]).mp h).2
  exact (expr_genCtxWf_fill H e' [.pairR e, .fork]).mpr ⟨h', hc⟩

-- The outer-item decomposition used in log_rel_structural.v:64–76.
example (H : ExprHead → Prop) (C : Ctx) (e : Expr) (b : Binder) (body : Expr)
    (hw : GenCtxWf H (C ++ [.letL b body])) :
    GenCtxWf H C ∧ H (.let_ b) ∧ GenExprWf H body ∧
    fillCtx (C ++ [.letL b body]) e = .let_ b (fillCtx C e) body := by
  obtain ⟨hc, hh, ht⟩ := (genCtxWf_snoc H C _).mp hw
  rw [fillCtx_append]
  exact ⟨hc, hh, ht body (List.mem_singleton.mpr rfl), rfl⟩

-- The generic layer sees this same call step and continuation.
example (p : SimpLang.Prog) (f : Ident) (fn : Func) (v : Val) (σ : State)
    (h : p[f]? = some fn) :
    simpLang.baseStep p (Simuliris.ofCall (Λ := simpLang) f v) σ (applyFunc fn v) σ [] :=
  (Simuliris.call_base_step (Λ := simpLang) p f v _ _ _ _).mpr ⟨fn, h, rfl, rfl, rfl⟩

example : (inferInstance : DecidableEq LockState) = instDecidableEqLockState := rfl

example (v : Val) : Pos.Countable.decode (Pos.Countable.encode v) = some v :=
  Pos.Countable.decode_encode v

example : binOpEvalInt .quot (-7) 3 = some (.int (-2)) := by decide
example : binOpEvalInt .rem (-7) 3 = some (.int (-1)) := by decide
example : binOpEvalInt .quot 1 0 = none := rfl
example : binOpEvalInt .shiftL (-8) (-1) = some (.int (-4)) := by decide
example : binOpEval .eq (.lit .poison) (.lit .poison) = none := rfl
example (l : Loc) : ¬ ValWf (.pair (.lit .unit) (.injL (.lit (.loc l)))) :=
  fun h => h.2

example (s : State) (l : Loc) (v : Val) (n : Nat) (h : s.heap[l]? = some (.read n, v)) :
    BaseStep ∅ (.load .na1 (.val (.lit (.loc l)))) s (.load .na2 (.val (.lit (.loc l))))
      (stateUpdHeap (·.insert l (.read (n+1), v)) s) [] := .loadNa1 l v s n h

#print axioms stateInit_wf
#print axioms valCountable
#print axioms exprSplitHead_inj
#print axioms heapArray_lookup
#print axioms heapArray_map_disjoint
#print axioms lookup_freeMem_some
#print axioms heapWf_initMem
#print axioms heapWf_freeMem
#print axioms heapWf_insert
#print axioms alloc_fresh
#print axioms fill_eq
#print axioms SimpLang.substMap_substMap
#print axioms SimpLang.freeVars_substMap
#print axioms simpLangMixin
#print axioms simpLang
#print axioms expr_genEctxWf_fill
#print axioms expr_genCtxWf_fill
