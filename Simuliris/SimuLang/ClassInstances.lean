/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/class_instances.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Tactics
public import Simuliris.Std.TCFastDone

/-! Safety consequences and pure executions of SimuLang redexes. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang

@[rocq_alias simuliris.simulang.class_instances.language_to_val_eq]
theorem language_to_val_eq (e : Expr) :
    Simuliris.toVal (Λ := simpLang) e = SimpLang.toVal e := by
  unfold Simuliris.toVal
  dsimp only [simpLang]
  cases hv : SimpLang.toVal e with
  | some v => rw [to_val_class e v hv]
  | none =>
    cases hc : toClass e with
    | none => rfl
    | some c =>
      cases c with
      | exprVal v => rw [to_class_val e v hc] at hv; contradiction
      | exprCall => rfl

@[rocq_alias simuliris.simulang.class_instances.solve_sub_redexes_are_values]
meta def solveSubRedexesAreValues : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    intro K e' he hv
    change Ectx at K
    change _ = SimpLang.fill K e' at he
    cases K with
    | nil => rfl
    | cons ki K =>
      exfalso
      induction K generalizing ki e' with
      | nil =>
        rw [language_to_val_eq] at hv
        cases ki <;> simp only [SimpLang.fill, List.foldl_cons, List.foldl_nil,
          flip, fillItem] at he <;> cases he <;> contradiction
      | cons ki' K ih =>
        refine ih (fillItem ki e') ?_ ki' he
        rw [language_to_val_eq]
        exact fillItem_val_none _ _ (by rw [← language_to_val_eq]; exact hv))))

elab "solve_sub_redexes_are_values" : tactic => solveSubRedexesAreValues

@[rocq_alias simuliris.simulang.class_instances.prove_safe_implies]
meta def proveSafeImplies : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    constructor
    intro hs
    obtain hv | ⟨e', σ', efs, h⟩ := hs _ _ _ (.refl ..) _ 0 rfl
    · rw [language_to_val_eq] at hv
      contradiction
    have hh := prim_base_step _ _ _ _ _ _ h (by solve_sub_redexes_are_values)
    clear h hs
    cases hh)))

elab "prove_safe_implies" : tactic => proveSafeImplies

@[rocq_alias simuliris.simulang.class_instances.irred_unless_match]
instance irred_unless_match (v : Val) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ v', v = .injL v' ∨ v = .injR v')
      P (.match_ (.val v) x₁ e₁ x₂ e₂) σ := by
  prove_safe_implies
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩

@[rocq_alias simuliris.simulang.class_instances.solve_binop]
meta def solveBinOp : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    rename_i hev
    unfold binOpEval at hev
    rw [ite_eq_right (by decide)] at hev
    split at hev <;> first
      | contradiction
      | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | (simp only [binOpEvalInt] at hev
         split at hev
         · contradiction
         · exact ⟨⟨_, rfl⟩, ⟨_, rfl, by assumption⟩⟩)
      | (rename_i b
         cases b <;> first | contradiction | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩))))

elab "solve_binop" : tactic => solveBinOp

@[rocq_alias simuliris.simulang.class_instances.solve_unop]
meta def solveUnOp : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    rename_i hev
    unfold unOpEval at hev
    split at hev <;> first
      | contradiction
      | exact ⟨_, rfl⟩
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr ⟨_, rfl⟩)))

elab "solve_unop" : tactic => solveUnOp

@[rocq_alias simuliris.simulang.class_instances.safe_implies_plus]
instance safe_implies_plus (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .plus (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_minus]
instance safe_implies_minus (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .minus (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_rem]
instance safe_implies_rem (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n) ∧ n ≠ 0))
      P (.binOp .rem (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_mult]
instance safe_implies_mult (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .mult (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_quot]
instance safe_implies_quot (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n) ∧ n ≠ 0))
      P (.binOp .quot (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_and]
instance safe_implies_and (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang)
      (((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n))) ∨
       ((∃ b, v₁ = .lit (.bool b)) ∧ (∃ b, v₂ = .lit (.bool b))))
      P (.binOp .and (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_or]
instance safe_implies_or (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang)
      (((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n))) ∨
       ((∃ b, v₁ = .lit (.bool b)) ∧ (∃ b, v₂ = .lit (.bool b))))
      P (.binOp .or (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_xor]
instance safe_implies_xor (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang)
      (((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n))) ∨
       ((∃ b, v₁ = .lit (.bool b)) ∧ (∃ b, v₂ = .lit (.bool b))))
      P (.binOp .xor (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_shiftl]
instance safe_implies_shiftl (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .shiftL (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_shiftr]
instance safe_implies_shiftr (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .shiftR (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_le]
instance safe_implies_le (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .le (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

-- The Rocq instance named ge concerns LtOp.
@[rocq_alias simuliris.simulang.class_instances.safe_implies_ge]
instance safe_implies_ge (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .lt (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_offset]
instance safe_implies_offset (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ l, v₁ = .lit (.loc l)) ∧ (∃ n, v₂ = .lit (.int n)))
      P (.binOp .offset (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  solve_binop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_eq]
instance safe_implies_eq (v₁ v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (ValsCompareSafe v₁ v₂)
      P (.binOp .eq (.val v₁) (.val v₂)) σ := by
  prove_safe_implies
  rename_i hev
  unfold binOpEval at hev
  rw [ite_eq_left rfl] at hev
  split at hev <;> first | assumption | contradiction

@[rocq_alias simuliris.simulang.class_instances.safe_implies_neg]
instance safe_implies_neg (v : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v = .lit (.int n)) ∨ (∃ b, v = .lit (.bool b)))
      P (.unOp .neg (.val v)) σ := by
  prove_safe_implies
  solve_unop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_un_minus]
instance safe_implies_un_minus (v : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ n, v = .lit (.int n)) P (.unOp .minus (.val v)) σ := by
  prove_safe_implies
  solve_unop

@[rocq_alias simuliris.simulang.class_instances.safe_implies_var]
instance safe_implies_var (x : Ident) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) False P (.var x) σ := by
  prove_safe_implies

@[rocq_alias simuliris.simulang.class_instances.safe_implies_global_var]
instance safe_implies_global_var (x : Ident) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (x ∈ σ.globals) P (.globalVar x) σ := by
  prove_safe_implies
  assumption

@[rocq_alias simuliris.simulang.class_instances.safe_implies_call]
instance safe_implies_call (v v₂ : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ fn, v = .lit (.fn fn)) P (.call (.val v) (.val v₂)) σ := by
  prove_safe_implies
  exact ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_if]
instance safe_implies_if (v : Val) (e₁ e₂ : Expr) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ b, v = .lit (.bool b)) P (.ite (.val v) e₁ e₂) σ := by
  prove_safe_implies <;> exact ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_fst]
instance safe_implies_fst (v : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ v₁ v₂, v = .pair v₁ v₂) P (.fst (.val v)) σ := by
  prove_safe_implies
  exact ⟨_, _, rfl⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_snd]
instance safe_implies_snd (v : Val) (P : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) (∃ v₁ v₂, v = .pair v₁ v₂) P (.snd (.val v)) σ := by
  prove_safe_implies
  exact ⟨_, _, rfl⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_loadSc]
instance safe_implies_loadSc (σ : State) (vₗ : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang)
      (∃ l w n, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read n, w))
      P (.load .sc (.val vₗ)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_loadNa1]
instance safe_implies_loadNa1 (σ : State) (vₗ : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang)
      (∃ l w n, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read n, w))
      P (.load .na1 (.val vₗ)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_loadNa2]
instance safe_implies_loadNa2 (σ : State) (vₗ : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang)
      (∃ l w n, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read (n + 1), w))
      P (.load .na2 (.val vₗ)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_storeSc]
instance safe_implies_storeSc (σ : State) (vₗ : Val) (P : SimpLang.Prog) (v : Val) :
    SafeImplies (Λ := simpLang)
      (∃ l w, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read 0, w))
      P (.store .sc (.val vₗ) (.val v)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_storeNa1]
instance safe_implies_storeNa1 (σ : State) (vₗ : Val) (P : SimpLang.Prog) (v : Val) :
    SafeImplies (Λ := simpLang)
      (∃ l w, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read 0, w))
      P (.store .na1 (.val vₗ) (.val v)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_storeNa2]
instance safe_implies_storeNa2 (σ : State) (vₗ : Val) (P : SimpLang.Prog) (v : Val) :
    SafeImplies (Λ := simpLang)
      (∃ l w, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.write, w))
      P (.store .na2 (.val vₗ) (.val v)) σ := by
  prove_safe_implies
  rename_i h
  exact ⟨_, _, rfl, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_freeN]
instance safe_implies_freeN (σ : State) (vₗ vₙ : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang)
      (∃ l n, vₗ = .lit (.loc l) ∧ vₙ = .lit (.int n) ∧ 0 < n ∧ blockIsDyn l.block ∧
        ∀ m : Int, σ.heap[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n)
      P (.freeN (.val vₙ) (.val vₗ)) σ := by
  prove_safe_implies
  rename_i hn hd hh
  exact ⟨_, _, rfl, rfl, hn, hd, hh⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_allocN]
instance safe_implies_allocN (σ : State) (vₙ v : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang) (∃ n, vₙ = .lit (.int n) ∧ 0 < n)
      P (.allocN (.val vₙ) (.val v)) σ := by
  prove_safe_implies
  exact ⟨_, rfl, by assumption⟩

@[ipm_backtrack, rocq_alias simuliris.simulang.class_instances.safe_implies_storeScNa1]
instance safe_implies_storeScNa1 (o : Order) (σ : State) (vₗ : Val) (P : SimpLang.Prog) (v : Val)
    [h : Stdpp.TCFastDone (o ≠ .na2)] :
    SafeImplies (Λ := simpLang)
      (∃ l w, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read 0, w))
      P (.store o (.val vₗ) (.val v)) σ := by
  cases o with
  | sc | na1 => infer_instance
  | na2 => exact (h.tcFastDone rfl).elim

@[ipm_backtrack, rocq_alias simuliris.simulang.class_instances.safe_implies_loadScNa1]
instance safe_implies_loadScNa1 (o : Order) (σ : State) (vₗ : Val) (P : SimpLang.Prog)
    [h : Stdpp.TCFastDone (o ≠ .na2)] :
    SafeImplies (Λ := simpLang)
      (∃ l w n, vₗ = .lit (.loc l) ∧ σ.heap[l]? = some (.read n, w))
      P (.load o (.val vₗ)) σ := by
  cases o with
  | sc | na1 => infer_instance
  | na2 => exact (h.tcFastDone rfl).elim

/- The following facts survive quantification over the program and state
in `sim_safe_implies` and `sourceRed_safe_implies`. Prefer the stronger
facts when the state is available. -/

@[rocq_alias simuliris.simulang.class_instances.safe_implies_load_weak]
instance (priority := low) safe_implies_load_weak (σ : State) (vₗ : Val) (o : Order)
    (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang) (∃ l, vₗ = .lit (.loc l))
      P (.load o (.val vₗ)) σ := by
  cases o
  case' sc => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_loadSc σ vₗ P)
  case' na1 => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_loadNa1 σ vₗ P)
  case' na2 => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_loadNa2 σ vₗ P)
  all_goals
    rintro ⟨l, _, _, h, _⟩
    exact ⟨l, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_store_weak]
instance (priority := low) safe_implies_store_weak (σ : State) (vₗ : Val) (o : Order)
    (P : SimpLang.Prog) (v : Val) :
    SafeImplies (Λ := simpLang) (∃ l, vₗ = .lit (.loc l))
      P (.store o (.val vₗ) (.val v)) σ := by
  cases o
  case' sc => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_storeSc σ vₗ P v)
  case' na1 => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_storeNa1 σ vₗ P v)
  case' na2 => refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_storeNa2 σ vₗ P v)
  all_goals
    rintro ⟨l, _, h, _⟩
    exact ⟨l, h⟩

@[rocq_alias simuliris.simulang.class_instances.safe_implies_freeN_weak]
instance (priority := low) safe_implies_freeN_weak (σ : State) (vₗ vₙ : Val) (P : SimpLang.Prog) :
    SafeImplies (Λ := simpLang)
      (∃ l n, vₗ = .lit (.loc l) ∧ vₙ = .lit (.int n) ∧ 0 < n ∧ blockIsDyn l.block)
      P (.freeN (.val vₙ) (.val vₗ)) σ := by
  refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_freeN σ vₗ vₙ P)
  rintro ⟨l, n, hl, hn, hpos, hd, _⟩
  exact ⟨l, n, hl, hn, hpos, hd⟩

section PureExec

@[rocq_alias simuliris.simulang.class_instances.solve_exec_safe]
private meta def solveExecSafe : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (intros; subst_vars; solve_base_step)))

local elab "solve_exec_safe" : tactic => solveExecSafe

@[rocq_alias simuliris.simulang.class_instances.solve_exec_puredet]
private meta def solveExecPureDet : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (intros; inv_base_step <;> simp_all)))

local elab "solve_exec_puredet" : tactic => solveExecPureDet

@[rocq_alias simuliris.simulang.class_instances.solve_pure_exec]
private meta def solvePureExec : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    subst_vars
    intro h
    apply Relation.Iterate.once
    apply pure_base_step_pure_step
    constructor
    · solve_exec_safe
    · solve_exec_puredet)))

local elab "solve_pure_exec" : tactic => solvePureExec

@[rocq_alias simuliris.simulang.class_instances.pure_pairc]
instance pure_pairc (v₁ v₂ : Val) :
    PureExec (Λ := simpLang) True 1 (.pair (.val v₁) (.val v₂)) (.val (.pair v₁ v₂)) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_injlc]
instance pure_injlc (v : Val) :
    PureExec (Λ := simpLang) True 1 (.injL (.val v)) (.val (.injL v)) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_injrc]
instance pure_injrc (v : Val) :
    PureExec (Λ := simpLang) True 1 (.injR (.val v)) (.val (.injR v)) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_iota]
instance pure_iota (x : Binder) (e₂ : Expr) (v₁ : Val) :
    PureExec (Λ := simpLang) True 1 (.let_ x (.val v₁) e₂) (subst' x v₁ e₂) where
  pureExec := by solve_pure_exec

-- As in Iris.HeapLang, the evaluation premise fixes the output value
-- after instance synthesis, so synthesis alone cannot determine it.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias simuliris.simulang.class_instances.pure_unop]
instance pure_unop (op : UnOp) (v v' : Val) :
    PureExec (Λ := simpLang) (unOpEval op v = some v') 1 (.unOp op (.val v)) (.val v') where
  pureExec := by solve_pure_exec

-- The binary result is likewise determined by the evaluation premise.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias simuliris.simulang.class_instances.pure_binop]
instance (priority := low) pure_binop (op : BinOp) (v₁ v₂ v' : Val) :
    PureExec (Λ := simpLang) (binOpEval op v₁ v₂ = some v') 1
      (.binOp op (.val v₁) (.val v₂)) (.val v') where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_eqop]
instance (priority := default + 10) pure_eqop (v₁ v₂ : Val) :
    PureExec (Λ := simpLang) (ValsCompareSafe v₁ v₂) 1 (.binOp .eq (.val v₁) (.val v₂))
      (.val (.lit (.bool (decide (v₁ = v₂))))) := by
  constructor
  intro hc
  have he : binOpEval .eq v₁ v₂ = some (.lit (.bool (decide (v₁ = v₂)))) := by
    unfold binOpEval
    rw [ite_eq_left rfl, ite_eq_left hc]
  revert hc
  solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_if_true]
instance pure_if_true (e₁ e₂ : Expr) :
    PureExec (Λ := simpLang) True 1 (.ite (.val (.lit (.bool true))) e₁ e₂) e₁ where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_if_false]
instance pure_if_false (e₁ e₂ : Expr) :
    PureExec (Λ := simpLang) True 1 (.ite (.val (.lit (.bool false))) e₁ e₂) e₂ where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_while]
theorem pure_while (e₀ e₁ : Expr) :
    PureExec (Λ := simpLang) True 1 (.while_ e₀ e₁)
      (.ite e₀ (e₁ ;; .while_ e₀ e₁) (.val (.lit .unit))) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_fst]
instance pure_fst (v₁ v₂ : Val) :
    PureExec (Λ := simpLang) True 1 (.fst (.val (.pair v₁ v₂))) (.val v₁) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_snd]
instance pure_snd (v₁ v₂ : Val) :
    PureExec (Λ := simpLang) True 1 (.snd (.val (.pair v₁ v₂))) (.val v₂) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_match_inl]
instance pure_match_inl (v : Val) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr) :
    PureExec (Λ := simpLang) True 1 (.match_ (.val (.injL v)) x₁ e₁ x₂ e₂) (subst' x₁ v e₁) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.simulang.class_instances.pure_match_inr]
instance pure_match_inr (v : Val) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr) :
    PureExec (Λ := simpLang) True 1 (.match_ (.val (.injR v)) x₁ e₁ x₂ e₂) (subst' x₂ v e₂) where
  pureExec := by solve_pure_exec

end PureExec

end Simuliris.SimuLang
