/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/class_instances.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Tactics

/-! Pure execution and consequences of safety. -/

@[expose] public section

namespace Simuliris.TreeBorrows
open BorLang Stdpp

section PureExec

@[rocq_alias simuliris.tree_borrows.class_instances.solve_exec_safe]
private meta def solveExecSafe : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (intros; subst_vars; solve_base_step)))

local elab "solve_exec_safe" : tactic => solveExecSafe

@[rocq_alias simuliris.tree_borrows.class_instances.solve_exec_puredet]
private meta def solveExecPureDet : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (intros; inv_base_step <;> simp_all)))

local elab "solve_exec_puredet" : tactic => solveExecPureDet

@[rocq_alias simuliris.tree_borrows.class_instances.solve_pure_exec]
private meta def solvePureExec : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    subst_vars
    intro h
    apply Relation.Iterate.once
    apply pure_base_step_pure_step
    constructor
    case' safe => solve_exec_safe <;> try rfl
    case' det => solve_exec_puredet)))

local elab "solve_pure_exec" : tactic => solvePureExec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_iota_val]
instance pure_iota_val (x : Binder) (e₂ : Expr) (v₁ : Value) :
    PureExec (Λ := borLang) True 1 (.let_ x (.val v₁) e₂) (subst' x (.val v₁) e₂) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_iota_place]
instance pure_iota_place (x : Binder) (e₂ : Expr) (l : Loc) (t : Tag) (T : Nat) :
    PureExec (Λ := borLang) True 1 (.let_ x (.place l t T) e₂) (subst' x (ofResult (.place l t T)) e₂) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_iota_result]
instance pure_iota_result (x : Binder) (e₂ : Expr) (r : Result) :
    PureExec (Λ := borLang) True 1 (.let_ x (ofResult r) e₂) (subst' x (ofResult r) e₂) where
  pureExec := by solve_pure_exec; rw [to_of_result]; rfl

@[rocq_alias simuliris.tree_borrows.class_instances.pure_add]
instance pure_add (z₁ z₂ : Int) :
    PureExec (Λ := borLang) True 1 (.binOp .add tb(#[z₁]) tb(#[z₂])) tb(#[.int (z₁ + z₂)]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_sub]
instance pure_sub (z₁ z₂ : Int) :
    PureExec (Λ := borLang) True 1 (.binOp .sub tb(#[z₁]) tb(#[z₂])) tb(#[.int (z₁ - z₂)]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_le]
instance pure_le (z₁ z₂ : Int) :
    PureExec (Λ := borLang) True 1 (.binOp .le tb(#[z₁]) tb(#[z₂])) tb(#[scOfBool (decide (z₁ ≤ z₂))]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_lt]
instance pure_lt (z₁ z₂ : Int) :
    PureExec (Λ := borLang) True 1 (.binOp .lt tb(#[z₁]) tb(#[z₂])) tb(#[scOfBool (decide (z₁ < z₂))]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_offset]
instance pure_offset (l : Loc) (t : Tag) (z : Int) :
    PureExec (Λ := borLang) True 1 (.binOp .offset tb(#[.ptr l t]) tb(#[z]))
      tb(#[.ptr (l +ₗ z) t]) where
  pureExec := by solve_pure_exec

-- The output is fixed by the lookup in the explicit PureExec side condition.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias simuliris.tree_borrows.class_instances.pure_proj]
instance pure_proj (v : Value) (i : Int) (s : Scalar) :
    PureExec (Λ := borLang) (0 ≤ i ∧ v[i.toNat]? = some s) 1
      (.proj (.val v) tb(#[i])) tb(#[s]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_conc]
instance pure_conc (v₁ v₂ : Value) :
    PureExec (Λ := borLang) True 1 (.conc (.val v₁) (.val v₂)) (.val (v₁ ++ v₂)) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_ref]
instance pure_ref (l : Loc) (t : Tag) (T : Nat) :
    PureExec (Λ := borLang) True 1 (.ref (.place l t T)) tb(#[.ptr l t]) where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_deref]
instance pure_deref (l : Loc) (t : Tag) (T : Nat) :
    PureExec (Λ := borLang) True 1 (.deref tb(#[.ptr l t]) T) (.place l t T) where
  pureExec := by solve_pure_exec

-- The output is fixed by the lookup in the explicit PureExec side condition.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias simuliris.tree_borrows.class_instances.pure_case]
instance pure_case (i : Int) (el : List Expr) (e : Expr) :
    PureExec (Λ := borLang) (0 ≤ i ∧ el[i.toNat]? = some e) 1 (.case_ tb(#[i]) el) e where
  pureExec := by solve_pure_exec

@[rocq_alias simuliris.tree_borrows.class_instances.pure_while]
theorem pure_while (e₁ e₂ : Expr) :
    PureExec (Λ := borLang) True 1 (.while_ e₁ e₂)
      tb(if: ~e₁ then (~e₂ ;; while: ~e₁ do ~e₂ od) else #[☠]) where
  pureExec := by solve_pure_exec

end PureExec

section SafeReach

@[rocq_alias simuliris.tree_borrows.class_instances.language_to_val_eq]
theorem language_to_val_eq (e : Expr) :
    Simuliris.toVal (Λ := borLang) e = toResult e := by
  unfold Simuliris.toVal
  dsimp only
  cases hv : toResult e with
  | some v => rw [to_result_class e v hv]
  | none =>
    cases hc : toClass e with
    | none => rfl
    | some c =>
      cases c with
      | exprVal v => rw [to_class_result e v hc] at hv; contradiction
      | exprCall => rfl

@[rocq_alias simuliris.tree_borrows.class_instances.of_result_value]
theorem of_result_value (r : Result) (v : Value) (h : ofResult r = .val v) : r = .val v := by
  cases r <;> cases h
  rfl

@[rocq_alias simuliris.tree_borrows.class_instances.of_result_place]
theorem of_result_place (r : Result) (l : Loc) (tg : Tag) (T : Nat)
    (h : ofResult r = .place l tg T) : r = .place l tg T := by
  cases r <;> cases h
  rfl

@[rocq_alias simuliris.tree_borrows.class_instances.to_val_of_result]
theorem to_val_of_result (r : Result) :
    Simuliris.toVal (Λ := borLang) (ofResult r) = some r := by
  simp only [Simuliris.toVal, toClass, to_of_result]

@[rocq_alias simuliris.tree_borrows.class_instances.solve_sub_redexes_are_values]
meta def solveSubRedexesAreValues : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    intro K e' he hv
    change Ectx at K
    change _ = fill K e' at he
    cases K with
    | nil => rfl
    | cons ki K =>
      exfalso
      induction K generalizing ki e' with
      | nil =>
        cases ki <;> simp only [fill, List.foldl_cons, List.foldl_nil,
          flip, fillItem] at he <;> injection he <;> subst_vars <;>
          first | rw [to_val_of_result] at hv; contradiction | contradiction
      | cons ki' K ih =>
        refine ih (fillItem ki e') ?_ ki' he
        rw [language_to_val_eq]
        exact fillItem_no_result _ _ (by rw [← language_to_val_eq]; exact hv))))

scoped elab (priority := high) "solve_sub_redexes_are_values" : tactic => solveSubRedexesAreValues

@[rocq_alias simuliris.tree_borrows.class_instances.prove_safe_implies]
meta def proveSafeImplies : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.focus do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    constructor
    intro hs
    obtain hv | ⟨e', σ', efs, h⟩ := hs _ _ _ (.refl ..) _ 0 rfl
    · rw [language_to_val_eq] at hv
      contradiction
    have hh := prim_base_step _ _ _ _ _ _ h (by solve_sub_redexes_are_values)
    clear h hs
    inv_base_step
    -- Unify nested pair equalities first to avoid searching for witnesses inside tree maps.
    all_goals try refine ⟨_, _, _, ⟨rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
    all_goals try solve_by_elim (maxDepth := 20)
      [Exists.intro, And.intro, Or.inl, Or.inr, of_result_value, of_result_place])))

scoped elab (priority := high) "prove_safe_implies" : tactic => proveSafeImplies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_match_val]
instance safe_implies_match_val (r : Result) (el : List Expr) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ i e, r = .val [.int i] ∧ 0 ≤ i ∧ el[i.toNat]? = some e)
      P (.case_ (ofResult r) el) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_match_place]
instance safe_implies_match_place (l : Loc) (t : Tag) (T : Nat) (el : List Expr) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) False P (.case_ (.place l t T) el) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_add]
instance safe_implies_add (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ z₁ z₂, r₁ = .val [.int z₁] ∧ r₂ = .val [.int z₂])
      P (.binOp .add (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_sub]
instance safe_implies_sub (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ z₁ z₂, r₁ = .val [.int z₁] ∧ r₂ = .val [.int z₂])
      P (.binOp .sub (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_lt]
instance safe_implies_lt (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ z₁ z₂, r₁ = .val [.int z₁] ∧ r₂ = .val [.int z₂])
      P (.binOp .lt (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_le]
instance safe_implies_le (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ z₁ z₂, r₁ = .val [.int z₁] ∧ r₂ = .val [.int z₂])
      P (.binOp .le (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_offset]
instance safe_implies_offset (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ l t z, r₁ = .val [.ptr l t] ∧ r₂ = .val [.int z])
      P (.binOp .offset (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_eq]
instance safe_implies_eq (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ sc₁ sc₂, r₁ = .val [sc₁] ∧ r₂ = .val [sc₂] ∧
      (ScalarEq σ.shp sc₁ sc₂ ∨ ScalarNeq sc₁ sc₂))
      P (.binOp .eq (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_proj]
instance irred_proj (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ v i s, r₁ = .val v ∧ r₂ = .val [.int i] ∧
      0 ≤ i ∧ v[i.toNat]? = some s)
      P (.proj (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_proj_val]
instance irred_proj_val (v v₂ : Value) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ i s, v₂ = [.int i] ∧ 0 ≤ i ∧ v[i.toNat]? = some s)
      P (.proj (.val v) (.val v₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_proj_place]
instance irred_proj_place (l : Loc) (t : Tag) (T : Nat) (v₂ : Value) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) False
      P (.proj (.place l t T) (.val v₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_conc]
instance irred_conc (r₁ r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ v₁ v₂, r₁ = .val v₁ ∧ r₂ = .val v₂)
      P (.conc (ofResult r₁) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_ref_val]
instance irred_ref_val (r : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ l tg T, r = .place l tg T)
      P (.ref (ofResult r)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_deref_place]
instance irred_deref_place (l : Loc) (t : Tag) (T : Nat) (T' : Nat) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) False
      P (.deref (.place l t T) T') σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.irred_deref]
instance irred_deref (r : Result) (T : Nat) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ l t, r = .val [.ptr l t])
      P (.deref (ofResult r) T) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_call]
instance safe_implies_call (r r₂ : Result) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ fn, r = .val [.fnPtr fn])
      P (.call (ofResult r) (ofResult r₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_call_val]
instance safe_implies_call_val (v v₂ : Value) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ fn, v = [.fnPtr fn])
      P (.call (.val v) (.val v₂)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_call_place]
instance safe_implies_call_place (r : Result) (l : Loc) (t : Tag) (T : Nat) (P : Prog) (σ : State) :
    SafeImplies (Λ := borLang) (∃ fn, r = .val [.fnPtr fn])
      P (.call (ofResult r) (.place l t T)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_endcall]
instance safe_implies_endcall (P : Prog) (σ : State) (v : Value) :
    SafeImplies (Λ := borLang) (∃ c, v = [.callId c] ∧ c ∈ σ.scs ∧
      (treesAccessAllProtectedInitialized σ.scs c σ.strs).isSome)
      P (.endCall (.val v)) σ := by
  prove_safe_implies
  rename_i hc hread
  exact ⟨_, rfl, hc, Option.isSome_iff_exists.mpr ⟨_, hread⟩⟩

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_endcall_result_weak]
instance safe_implies_endcall_result_weak (P : Prog) (σ : State) (r : Result) :
    SafeImplies (Λ := borLang) (∃ c, r = .val [.callId c])
      P (.endCall (ofResult r)) σ := by
  prove_safe_implies
  rename_i c _ _ hv
  exact ⟨c, of_result_value _ _ (val_toValue (ofResult r) [.callId c] hv).symm⟩

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag]
instance safe_implies_retag (P : Prog) (σ : State) (v v' : Value)
    (pk : PointerKind) (im : InteriorMut) (sz : Nat) (rk : RetagKind) :
    SafeImplies (Λ := borLang) (∃ c ot l, v = [.ptr l ot] ∧ v' = [.callId c] ∧ c ∈ σ.scs ∧
      TreesContain ot σ.strs l.1 ∧ (retagPerm pk im rk = none ∨ ∃ trs1 trs2,
        ¬TreesContain σ.snp σ.strs l.1 ∧
        applyWithinTrees (createChild σ.scs ot σ.snp pk im rk c) l.1 σ.strs = some trs1 ∧
        applyWithinTrees (memoryAccess .read σ.scs σ.snp (l.2, sz)) l.1 trs1 = some trs2))
      P (.retag (.val v) (.val v') pk im sz rk) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag_place_l]
instance safe_implies_retag_place_l (P : Prog) (σ : State) (l : Loc) (t : Tag) (T T' : Nat)
    (v : Value) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) :
    SafeImplies (Λ := borLang) False
      P (.retag (.place l t T) (.val v) pk im T' rk) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag_place_r]
instance safe_implies_retag_place_r (P : Prog) (σ : State) (l : Loc) (t : Tag) (T T' : Nat)
    (v : Value) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) :
    SafeImplies (Λ := borLang) False
      P (.retag (.val v) (.place l t T) pk im T' rk) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag_place_r2]
instance safe_implies_retag_place_r2 (P : Prog) (σ : State) (l : Loc) (t : Tag) (T T' : Nat)
    (l' : Loc) (t' : Tag) (T'' : Nat) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) :
    SafeImplies (Λ := borLang) False
      P (.retag (.place l' t' T'') (.place l t T) pk im T' rk) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_copy_val]
instance safe_implies_copy_val (P : Prog) (σ : State) (r : Result) :
    SafeImplies (Λ := borLang) (∃ l t T, r = .place l t T)
      P (.copy (ofResult r)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_copy_place]
instance safe_implies_copy_place (P : Prog) (σ : State) (l : Loc) (tg : Tag) (sz : Nat) :
    SafeImplies (Λ := borLang)
      ((∃ v, readMem l sz σ.shp = some v ∧ TreesContain tg σ.strs l.1 ∧
        (applyWithinTrees (memoryAccess .read σ.scs tg (l.2, sz)) l.1 σ.strs).isSome ∧ sz ≠ 0) ∨
        ∃ v, readMem l sz σ.shp = some v ∧ sz = 0)
      P (.copy (.place l tg sz)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_val_left1]
instance safe_implies_write_val_left1 (P : Prog) (σ : State) (v v' : Value) :
    SafeImplies (Λ := borLang) False
      P (.write (.val v) (.val v')) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_val_left2]
instance safe_implies_write_val_left2 (P : Prog) (σ : State) (v : Value) (l : Loc) (t : Tag) (T : Nat) :
    SafeImplies (Λ := borLang) False
      P (.write (.val v) (.place l t T)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_place_right]
instance safe_implies_write_place_right (P : Prog) (σ : State) (l' : Loc) (t' : Tag) (T' : Nat)
    (l : Loc) (t : Tag) (T : Nat) :
    SafeImplies (Λ := borLang) False
      P (.write (.place l' t' T') (.place l t T)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write]
instance (priority := 1100) safe_implies_write (P : Prog) (σ : State) (l : Loc) (t : Tag)
    (sz : Nat) (v : Value) :
    SafeImplies (Λ := borLang) ((∀ i : Nat, i < v.length → l +ₗ i ∈ GMap.dom σ.shp) ∧
      (TreesContain t σ.strs l.1 ∧
        (applyWithinTrees (memoryAccess .write σ.scs t (l.2, v.length)) l.1 σ.strs).isSome ∨
        sz = 0) ∧ v.length = sz)
      P (.write (.place l t sz) (.val v)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_result]
instance safe_implies_write_result (P : Prog) (σ : State) (r r' : Result) :
    SafeImplies (Λ := borLang) (∃ l tg T v, r = .place l tg T ∧ r' = .val v)
      P (.write (ofResult r) (ofResult r')) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_place_result]
instance safe_implies_write_place_result (P : Prog) (l : Loc) (tg : Tag) (sz : Nat) (σ : State) (r' : Result) :
    SafeImplies (Λ := borLang) (∃ v, r' = .val v ∧ v.length = sz)
      P (.write (.place l tg sz) (ofResult r')) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_alloc]
instance safe_implies_alloc (P : Prog) (σ : State) (sz : Nat) :
    SafeImplies (Λ := borLang) (sz > 0) P (.alloc sz) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_alloc_strong]
instance (priority := default - 2) safe_implies_alloc_strong (P : Prog) (σ : State) (sz : Nat) :
    SafeImplies (Λ := borLang) (sz > 0 ∧ σ.strs[freshBlock σ.shp]? = none) P (.alloc sz) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_free_val]
instance safe_implies_free_val (P : Prog) (σ : State) (r : Result) :
    SafeImplies (Λ := borLang) (∃ l tg T, r = .place l tg T)
      P (.free (ofResult r)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_free]
instance safe_implies_free (P : Prog) (σ : State) (l : Loc) (t : Tag) (sz : Nat) :
    SafeImplies (Λ := borLang) (∃ trs', (∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < sz) ∧
      sz > 0 ∧ TreesContain t σ.strs l.1 ∧
      applyWithinTrees (memoryDeallocate σ.scs t (l.2, sz)) l.1 σ.strs = some trs')
      P (.free (.place l t sz)) σ := by
  prove_safe_implies

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_write_weak]
instance (priority := low) safe_implies_write_weak (P : Prog) (σ : State) (l : Loc) (t : Tag) (sz : Nat) (v : Value) :
    SafeImplies (Λ := borLang) (v.length = sz)
      P (.write (.place l t sz) (.val v)) σ := by
  exact safe_implies_weaken _ _ _ _ _ (fun h => h.2.2) (safe_implies_write P σ l t sz v)

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag_weak]
instance (priority := low) safe_implies_retag_weak (P : Prog) (σ : State) (v v' : Value)
    (pk : PointerKind) (im : InteriorMut) (sz : Nat) (rk : RetagKind) :
    SafeImplies (Λ := borLang) (∃ c ot l, v = [.ptr l ot] ∧ v' = [.callId c])
      P (.retag (.val v) (.val v') pk im sz rk) σ := by
  refine safe_implies_weaken _ _ _ _ _ ?_ (safe_implies_retag P σ v v' pk im sz rk)
  rintro ⟨c, ot, l, h₁, h₂, _⟩
  exact ⟨c, ot, l, h₁, h₂⟩

@[rocq_alias simuliris.tree_borrows.class_instances.safe_implies_retag_result_weak]
instance (priority := low) safe_implies_retag_result_weak (P : Prog) (σ : State) (r r' : Result)
    (pk : PointerKind) (im : InteriorMut) (sz : Nat) (rk : RetagKind) :
    SafeImplies (Λ := borLang) (∃ c ot l, r = .val [.ptr l ot] ∧ r' = .val [.callId c])
      P (.retag (ofResult r) (ofResult r') pk im sz rk) σ := by
  prove_safe_implies

end SafeReach

end Simuliris.TreeBorrows
