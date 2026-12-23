/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/language.v at 669e5f6.
-/
module

public import Iris.Std.Relation
public import Simuliris.Std.Subperm
public import Simuliris.Std.FiniteMap
public import Iris.Algebra.OFE

@[expose] public section

namespace Simuliris
open GMap

@[rocq_alias simuliris.simulation.language.thread_id]
abbrev ThreadId := Nat

universe e v f k s

section LanguageMixin

/-- Expressions in a special class are either values or calls with a value argument. -/
@[rocq_alias simuliris.simulation.language.mixin_expr_class]
inductive MixinExprClass (Val : Type v) where
  | exprVal (v : Val)
  | exprCall (fnName : Ident) (arg : Val)

attribute [rocq_alias simuliris.simulation.language.ExprVal] MixinExprClass.exprVal
attribute [rocq_alias simuliris.simulation.language.ExprCall] MixinExprClass.exprCall

local notation "mixin_prog " F:max => GMap Ident F

@[rocq_alias simuliris.simulation.language.LanguageMixin]
structure LanguageMixin {Expr : Type e} {Val : Type v} {Func : Type f}
    {Ectx : Type k} {State : Type s}
    (ofClass : MixinExprClass Val → Expr)
    (toClass : Expr → Option (MixinExprClass Val))
    (emptyEctx : Ectx) (compEctx : Ectx → Ectx → Ectx) (fill : Ectx → Expr → Expr)
    (substMap : GMap Ident Val → Expr → Expr) (freeVars : Expr → GSet Ident)
    (applyFunc : Func → Val → Expr)
    (baseStep : mixin_prog Func → Expr → State → Expr → State → List Expr → Prop) : Prop where
  to_of_class (c) : toClass (ofClass c) = some c
  of_to_class (e c) : toClass e = some c → ofClass c = e
  val_base_step (p v σ₁ e₂ σ₂ efs) :
    baseStep p (ofClass (.exprVal v)) σ₁ e₂ σ₂ efs → False
  call_base_step (p f v σ₁ e₂ σ₂ efs) :
    baseStep p (ofClass (.exprCall f v)) σ₁ e₂ σ₂ efs ↔
    ∃ fn, p[f]? = some fn ∧ e₂ = applyFunc fn v ∧ σ₂ = σ₁ ∧ efs = []
  subst_map_empty (e) : substMap ∅ e = e
  subst_map_subst_map (xs ys e) :
    substMap xs (substMap ys e) = substMap (ys ∪ₘ xs) e
  subst_map_free_vars (xs₁ xs₂ : GMap Ident Val) (e : Expr) :
    (∀ x : Ident, x ∈ freeVars e → xs₁[x]? = xs₂[x]?) → substMap xs₁ e = substMap xs₂ e
  free_vars_subst_map (xs e) :
    freeVars (substMap xs e) = freeVars e \ dom xs
  fill_empty (e) : fill emptyEctx e = e
  fill_comp (K₁ K₂ e) : fill K₁ (fill K₂ e) = fill (compEctx K₁ K₂) e
  fill_inj (K) : Function.Injective (fill K)
  fill_class (K e) :
    (toClass (fill K e)).isSome → K = emptyEctx ∨ ∃ v, toClass e = some (.exprVal v)
  /-- A decomposition with a non-value hole contains the head redex. -/
  step_by_val (p K' Kᵣ e₁' eᵣ σ₁ e₂ σ₂ efs) :
    fill K' e₁' = fill Kᵣ eᵣ →
    (match toClass e₁' with | some (.exprVal _) => False | _ => True) →
    baseStep p eᵣ σ₁ e₂ σ₂ efs →
    ∃ K'', Kᵣ = compEctx K' K''
  /-- Wrapping a non-value in a nonempty context cannot add a head redex. -/
  base_ctx_step_val (p K e σ₁ e₂ σ₂ efs) :
    baseStep p (fill K e) σ₁ e₂ σ₂ efs →
    K = emptyEctx ∨ ∃ v, toClass e = some (.exprVal v)

attribute [rocq_alias simuliris.simulation.language.Build_LanguageMixin] LanguageMixin.mk
attribute [rocq_alias simuliris.simulation.language.mixin_to_of_class] LanguageMixin.to_of_class
attribute [rocq_alias simuliris.simulation.language.mixin_of_to_class] LanguageMixin.of_to_class
attribute [rocq_alias simuliris.simulation.language.mixin_val_base_step] LanguageMixin.val_base_step
attribute [rocq_alias simuliris.simulation.language.mixin_call_base_step] LanguageMixin.call_base_step
attribute [rocq_alias simuliris.simulation.language.mixin_subst_map_empty] LanguageMixin.subst_map_empty
attribute [rocq_alias simuliris.simulation.language.mixin_subst_map_subst_map] LanguageMixin.subst_map_subst_map
attribute [rocq_alias simuliris.simulation.language.mixin_subst_map_free_vars] LanguageMixin.subst_map_free_vars
attribute [rocq_alias simuliris.simulation.language.mixin_free_vars_subst_map] LanguageMixin.free_vars_subst_map
attribute [rocq_alias simuliris.simulation.language.mixin_fill_empty] LanguageMixin.fill_empty
attribute [rocq_alias simuliris.simulation.language.mixin_fill_comp] LanguageMixin.fill_comp
attribute [rocq_alias simuliris.simulation.language.mixin_fill_inj] LanguageMixin.fill_inj
attribute [rocq_alias simuliris.simulation.language.mixin_fill_class] LanguageMixin.fill_class
attribute [rocq_alias simuliris.simulation.language.mixin_step_by_val] LanguageMixin.step_by_val
attribute [rocq_alias simuliris.simulation.language.mixin_base_ctx_step_val] LanguageMixin.base_ctx_step_val

end LanguageMixin

local notation "mixin_prog " F:max => GMap Ident F

@[rocq_alias simuliris.simulation.language.language]
structure Language where
  expr : Type e
  val : Type v
  func : Type f
  ectx : Type k
  state : Type s
  ofClass : MixinExprClass val → expr
  toClass : expr → Option (MixinExprClass val)
  emptyEctx : ectx
  compEctx : ectx → ectx → ectx
  fill : ectx → expr → expr
  substMap : GMap Ident val → expr → expr
  freeVars : expr → GSet Ident
  applyFunc : func → val → expr
  baseStep : mixin_prog func → expr → state → expr → state → List expr → Prop
  languageMixin : LanguageMixin ofClass toClass emptyEctx compEctx fill
    substMap freeVars applyFunc baseStep

attribute [rocq_alias simuliris.simulation.language.Language] Language.mk
attribute [rocq_alias simuliris.simulation.language.expr] Language.expr
attribute [rocq_alias simuliris.simulation.language.val] Language.val
attribute [rocq_alias simuliris.simulation.language.func] Language.func
attribute [rocq_alias simuliris.simulation.language.ectx] Language.ectx
attribute [rocq_alias simuliris.simulation.language.state] Language.state
attribute [rocq_alias simuliris.simulation.language.of_class] Language.ofClass
attribute [rocq_alias simuliris.simulation.language.to_class] Language.toClass
attribute [rocq_alias simuliris.simulation.language.empty_ectx] Language.emptyEctx
attribute [rocq_alias simuliris.simulation.language.comp_ectx] Language.compEctx
attribute [rocq_alias simuliris.simulation.language.fill] Language.fill
attribute [rocq_alias simuliris.simulation.language.subst_map] Language.substMap
attribute [rocq_alias simuliris.simulation.language.free_vars] Language.freeVars
attribute [rocq_alias simuliris.simulation.language.apply_func] Language.applyFunc
attribute [rocq_alias simuliris.simulation.language.base_step] Language.baseStep
attribute [rocq_alias simuliris.simulation.language.language_mixin] Language.languageMixin

@[rocq_alias simuliris.simulation.language.expr_class]
abbrev ExprClass (Λ : Language) := MixinExprClass Λ.val

/-- A program maps function names to their bodies. -/
@[rocq_alias simuliris.simulation.language.prog]
abbrev Prog (Λ : Language) := mixin_prog Λ.func

variable {Λ : Language}

@[rocq_alias simuliris.simulation.language.to_val]
def toVal (e : Λ.expr) : Option Λ.val :=
  match Λ.toClass e with
  | some (.exprVal v) => some v
  | _ => none

@[rocq_alias simuliris.simulation.language.of_val]
def ofVal (v : Λ.val) := Λ.ofClass (.exprVal v)

@[rocq_alias simuliris.simulation.language.to_call]
def toCall (e : Λ.expr) : Option (Ident × Λ.val) :=
  match Λ.toClass e with
  | some (.exprCall f v) => some (f, v)
  | _ => none

@[rocq_alias simuliris.simulation.language.of_call]
def ofCall (f : Ident) (v : Λ.val) := Λ.ofClass (.exprCall f v)

section Language

@[simp, rocq_alias simuliris.simulation.language.to_of_class]
theorem to_of_class (c : ExprClass Λ) : Λ.toClass (Λ.ofClass c) = some c :=
  Λ.languageMixin.to_of_class c

@[rocq_alias simuliris.simulation.language.of_to_class]
theorem of_to_class (e : Λ.expr) (c : ExprClass Λ) : Λ.toClass e = some c → Λ.ofClass c = e :=
  Λ.languageMixin.of_to_class e c

@[simp, rocq_alias simuliris.simulation.language.to_val_of_call]
theorem toVal_ofCall (f : Ident) (v : Λ.val) : toVal (ofCall f v) = none := by
  rw [toVal, ofCall, to_of_class]

@[simp, rocq_alias simuliris.simulation.language.to_call_of_val]
theorem toCall_ofVal (v : Λ.val) : toCall (ofVal v) = none := by
  rw [toCall, ofVal, to_of_class]

@[rocq_alias simuliris.simulation.language.is_val_is_class]
theorem is_val_is_class (e : Λ.expr) : (toVal e).isSome → (Λ.toClass e).isSome := by
  unfold toVal
  cases Λ.toClass e <;> simp

@[rocq_alias simuliris.simulation.language.is_call_is_class]
theorem is_call_is_class (e : Λ.expr) : (toCall e).isSome → (Λ.toClass e).isSome := by
  unfold toCall
  cases Λ.toClass e <;> simp

@[rocq_alias simuliris.simulation.language.val_base_step]
theorem val_base_step (p : Prog Λ) (v : Λ.val) (σ₁ : Λ.state) (e₂ : Λ.expr) (σ₂ : Λ.state)
    (efs : List Λ.expr) : Λ.baseStep p (Λ.ofClass (.exprVal v)) σ₁ e₂ σ₂ efs → False :=
  Λ.languageMixin.val_base_step p v σ₁ e₂ σ₂ efs

@[rocq_alias simuliris.simulation.language.call_base_step]
theorem call_base_step (p : Prog Λ) (f : Ident) (v : Λ.val) (σ₁ : Λ.state) (e₂ : Λ.expr)
    (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.baseStep p (Λ.ofClass (.exprCall f v)) σ₁ e₂ σ₂ efs ↔
    ∃ fn, p[f]? = some fn ∧ e₂ = Λ.applyFunc fn v ∧ σ₂ = σ₁ ∧ efs = [] :=
  Λ.languageMixin.call_base_step p f v σ₁ e₂ σ₂ efs

@[simp, rocq_alias simuliris.simulation.language.subst_map_empty]
theorem substMap_empty (e : Λ.expr) : Λ.substMap ∅ e = e :=
  Λ.languageMixin.subst_map_empty e

@[rocq_alias simuliris.simulation.language.subst_map_free_vars]
theorem substMap_freeVars (xs₁ xs₂ : GMap Ident Λ.val) (e : Λ.expr) :
    (∀ x : Ident, x ∈ Λ.freeVars e → xs₁[x]? = xs₂[x]?) →
    Λ.substMap xs₁ e = Λ.substMap xs₂ e :=
  Λ.languageMixin.subst_map_free_vars xs₁ xs₂ e

@[rocq_alias simuliris.simulation.language.subst_map_subst_map]
theorem substMap_substMap (xs ys : GMap Ident Λ.val) (e : Λ.expr) :
    Λ.substMap xs (Λ.substMap ys e) = Λ.substMap (ys ∪ₘ xs) e :=
  Λ.languageMixin.subst_map_subst_map xs ys e

@[rocq_alias simuliris.simulation.language.free_vars_subst_map]
theorem freeVars_substMap (xs : GMap Ident Λ.val) (e : Λ.expr) :
    Λ.freeVars (Λ.substMap xs e) = Λ.freeVars e \ dom xs :=
  Λ.languageMixin.free_vars_subst_map xs e

@[simp, rocq_alias simuliris.simulation.language.fill_empty]
theorem fill_empty (e : Λ.expr) : Λ.fill Λ.emptyEctx e = e :=
  Λ.languageMixin.fill_empty e

@[rocq_alias simuliris.simulation.language.fill_comp]
theorem fill_comp (K₁ K₂ : Λ.ectx) (e : Λ.expr) :
    Λ.fill K₁ (Λ.fill K₂ e) = Λ.fill (Λ.compEctx K₁ K₂) e :=
  Λ.languageMixin.fill_comp K₁ K₂ e

@[rocq_alias simuliris.simulation.language.fill_inj]
theorem fill_inj (K : Λ.ectx) : Function.Injective (Λ.fill K) :=
  Λ.languageMixin.fill_inj K

@[rocq_alias simuliris.simulation.language.fill_class']
theorem fill_class' (K : Λ.ectx) (e : Λ.expr) :
    (Λ.toClass (Λ.fill K e)).isSome →
    K = Λ.emptyEctx ∨ ∃ v, Λ.toClass e = some (.exprVal v) :=
  Λ.languageMixin.fill_class K e

@[rocq_alias simuliris.simulation.language.step_by_val']
theorem step_by_val' (p : Prog Λ) (K' Kᵣ : Λ.ectx) (e₁' eᵣ : Λ.expr)
    (σ₁ : Λ.state) (e₂ : Λ.expr) (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.fill K' e₁' = Λ.fill Kᵣ eᵣ →
    (match Λ.toClass e₁' with | some (.exprVal _) => False | _ => True) →
    Λ.baseStep p eᵣ σ₁ e₂ σ₂ efs →
    ∃ K'', Kᵣ = Λ.compEctx K' K'' := by
  intro hf hv
  apply Λ.languageMixin.step_by_val p K' Kᵣ e₁' eᵣ σ₁ e₂ σ₂ efs hf
  split <;> simp_all

@[rocq_alias simuliris.simulation.language.base_ctx_step_val']
theorem base_ctx_step_val' (p : Prog Λ) (K : Λ.ectx) (e : Λ.expr)
    (σ₁ : Λ.state) (e₂ : Λ.expr) (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.baseStep p (Λ.fill K e) σ₁ e₂ σ₂ efs →
    K = Λ.emptyEctx ∨ ∃ v, Λ.toClass e = some (.exprVal v) :=
  Λ.languageMixin.base_ctx_step_val p K e σ₁ e₂ σ₂ efs

@[rocq_alias simuliris.simulation.language.fill_class]
theorem fill_class (K : Λ.ectx) (e : Λ.expr) :
    (Λ.toClass (Λ.fill K e)).isSome → K = Λ.emptyEctx ∨ (toVal e).isSome := by
  intro h
  rcases fill_class' K e h with hK | ⟨v, hv⟩
  · exact .inl hK
  · exact .inr (by simp [toVal, hv])

@[rocq_alias simuliris.simulation.language.step_by_val]
theorem step_by_val (p : Prog Λ) (K' Kᵣ : Λ.ectx) (e₁' eᵣ : Λ.expr)
    (σ₁ : Λ.state) (e₂ : Λ.expr) (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.fill K' e₁' = Λ.fill Kᵣ eᵣ →
    toVal e₁' = none → Λ.baseStep p eᵣ σ₁ e₂ σ₂ efs →
    ∃ K'', Kᵣ = Λ.compEctx K' K'' := by
  intro hf hv
  apply step_by_val' p K' Kᵣ e₁' eᵣ σ₁ e₂ σ₂ efs hf
  unfold toVal at hv
  split <;> simp_all

@[rocq_alias simuliris.simulation.language.base_ctx_step_val]
theorem base_ctx_step_val (p : Prog Λ) (K : Λ.ectx) (e : Λ.expr)
    (σ₁ : Λ.state) (e₂ : Λ.expr) (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.baseStep p (Λ.fill K e) σ₁ e₂ σ₂ efs →
    K = Λ.emptyEctx ∨ (toVal e).isSome := by
  intro h
  rcases base_ctx_step_val' p K e σ₁ e₂ σ₂ efs h with hK | ⟨v, hv⟩
  · exact .inl hK
  · exact .inr (by simp [toVal, hv])

@[rocq_alias simuliris.simulation.language.call_base_step_inv]
theorem call_base_step_inv (p : Prog Λ) (f : Ident) (v : Λ.val) (σ₁ : Λ.state) (e₂ : Λ.expr)
    (σ₂ : Λ.state) (efs : List Λ.expr) :
    Λ.baseStep p (Λ.ofClass (.exprCall f v)) σ₁ e₂ σ₂ efs →
    ∃ fn, p[f]? = some fn ∧ e₂ = Λ.applyFunc fn v ∧ σ₂ = σ₁ ∧ efs = [] :=
  (call_base_step p f v σ₁ e₂ σ₂ efs).mp

@[rocq_alias simuliris.simulation.language.call_base_step_intro]
theorem call_base_step_intro (p : Prog Λ) (f : Ident) (v : Λ.val) (fn : Λ.func) (σ₁ : Λ.state)
    (h : p[f]? = some fn) : Λ.baseStep p (ofCall f v) σ₁ (Λ.applyFunc fn v) σ₁ [] :=
  (call_base_step p f v σ₁ _ σ₁ []).mpr ⟨fn, h, rfl, rfl, rfl⟩

@[rocq_alias simuliris.simulation.language.base_reducible]
def BaseReducible (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∃ e' σ' efs, Λ.baseStep p e σ e' σ' efs

@[rocq_alias simuliris.simulation.language.base_irreducible]
def BaseIrreducible (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∀ e' σ' efs, ¬ Λ.baseStep p e σ e' σ' efs

@[rocq_alias simuliris.simulation.language.base_stuck]
def BaseStuck (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  toVal e = none ∧ BaseIrreducible p e σ

/-- The only possible non-value redex position is at the root. -/
@[rocq_alias simuliris.simulation.language.sub_redexes_are_values]
def SubRedexesAreValues (e : Λ.expr) : Prop :=
  ∀ K e', e = Λ.fill K e' → toVal e' = none → K = Λ.emptyEctx

/-- For list contexts, it suffices to check the immediate holes. A non-value
remains a non-value while the inner context is filled. -/
theorem subRedexes_of_fillItem {E V I : Type _} (value : E → Option V) (item : I → E → E)
    (hfill : ∀ k x, value x = none → value (item k x) = none)
    {e : E} (h : ∀ k x, e = item k x → (value x).isSome) :
    ∀ (K : List I) x, e = K.foldl (flip item) x → value x = none → K = [] := by
  rintro (_ | ⟨k, K⟩) x he hx
  · rfl
  exfalso
  induction K generalizing k x with
  | nil => exact Option.not_isSome_iff_eq_none.mpr hx (h k x he)
  | cons k' K ih => exact ih k' _ he (hfill k x hx)

@[rocq_alias simuliris.simulation.language.prim_step]
inductive PrimStep (p : Prog Λ) : Λ.expr → Λ.state → Λ.expr → Λ.state → List Λ.expr → Prop where
  | step (K e₁ e₂ σ₁ σ₂ e₁' e₂' efs) :
    e₁ = Λ.fill K e₁' → e₂ = Λ.fill K e₂' →
    Λ.baseStep p e₁' σ₁ e₂' σ₂ efs → PrimStep p e₁ σ₁ e₂ σ₂ efs

attribute [rocq_alias simuliris.simulation.language.Prim_step] PrimStep.step

@[rocq_alias simuliris.simulation.language.Prim_step']
theorem prim_step' (p : Prog Λ) (K : Λ.ectx) (e₁ : Λ.expr) (σ₁ : Λ.state)
    (e₂ : Λ.expr) (σ₂ : Λ.state) (efs : List Λ.expr)
    (h : Λ.baseStep p e₁ σ₁ e₂ σ₂ efs) :
    PrimStep p (Λ.fill K e₁) σ₁ (Λ.fill K e₂) σ₂ efs :=
  .step K _ _ _ _ _ _ _ rfl rfl h

@[rocq_alias simuliris.simulation.language.reducible]
def Reducible (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∃ e' σ' efs, PrimStep p e σ e' σ' efs

@[rocq_alias simuliris.simulation.language.irreducible]
def Irreducible (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∀ e' σ' efs, ¬ PrimStep p e σ e' σ' efs

@[rocq_alias simuliris.simulation.language.stuck]
def Stuck (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  toVal e = none ∧ Irreducible p e σ

@[rocq_alias simuliris.simulation.language.not_stuck]
def NotStuck (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) : Prop :=
  (toVal e).isSome ∨ Reducible p e σ

@[rocq_alias simuliris.simulation.language.prim_step_inv]
theorem prim_step_inv (p : Prog Λ) (e₁ e₂ σ₁ σ₂ efs) :
    PrimStep p e₁ σ₁ e₂ σ₂ efs →
    ∃ K e₁' e₂', e₁ = Λ.fill K e₁' ∧ e₂ = Λ.fill K e₂' ∧ Λ.baseStep p e₁' σ₁ e₂' σ₂ efs := by
  rintro ⟨K, _, _, _, _, e₁', e₂', _, h₁, h₂, hb⟩
  exact ⟨K, e₁', e₂', h₁, h₂, hb⟩

@[simp, rocq_alias simuliris.simulation.language.to_of_val]
theorem to_of_val (v : Λ.val) : toVal (ofVal v) = some v := by
  rw [toVal, ofVal, to_of_class]

@[rocq_alias simuliris.simulation.language.of_to_val]
theorem of_to_val (e : Λ.expr) (v) (h : toVal e = some v) : ofVal v = e := by
  apply of_to_class
  unfold toVal at h
  split at h <;> simp_all

@[rocq_alias simuliris.simulation.language.of_to_val_flip]
theorem of_to_val_flip (v : Λ.val) (e) : ofVal v = e → toVal e = some v := by
  rintro rfl
  exact to_of_val v

@[rocq_alias simuliris.simulation.language.val_base_stuck]
theorem val_base_stuck (p : Prog Λ) (e σ e' σ' efs) (h : Λ.baseStep p e σ e' σ' efs) :
    toVal e = none := by
  cases hv : toVal e with
  | none => rfl
  | some v =>
    rw [← of_to_val e v hv] at h
    exact (val_base_step p v σ e' σ' efs h).elim

@[rocq_alias simuliris.simulation.language.fill_val]
theorem fill_val (K : Λ.ectx) (e) (h : (toVal (Λ.fill K e)).isSome) : (toVal e).isSome := by
  rcases fill_class K e (is_val_is_class _ h) with rfl | he
  · simpa using h
  · exact he

@[rocq_alias simuliris.simulation.language.val_stuck]
theorem val_stuck (p : Prog Λ) (e σ e' σ' efs) (h : PrimStep p e σ e' σ' efs) :
    toVal e = none := by
  obtain ⟨K, e₁, e₂, rfl, rfl, hb⟩ := prim_step_inv p e e' σ σ' efs h
  have hh := val_base_stuck p e₁ σ e₂ σ' efs hb
  exact Option.not_isSome_iff_eq_none.mp fun hv =>
    Option.not_isSome_iff_eq_none.mpr hh (fill_val K e₁ hv)

@[simp, rocq_alias simuliris.simulation.language.to_of_call]
theorem to_of_call (f : Ident) (v : Λ.val) : toCall (ofCall f v) = some (f, v) := by
  rw [toCall, ofCall, to_of_class]

@[rocq_alias simuliris.simulation.language.of_to_call]
theorem of_to_call (e : Λ.expr) (f v) (h : toCall e = some (f, v)) : ofCall f v = e := by
  apply of_to_class
  unfold toCall at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    assumption
  · contradiction

@[rocq_alias simuliris.simulation.language.of_to_call_flip]
theorem of_to_call_flip (f : Ident) (v : Λ.val) (e) : ofCall f v = e → toCall e = some (f, v) := by
  rintro rfl
  exact to_of_call f v

@[rocq_alias simuliris.simulation.language.not_reducible]
theorem not_reducible (p : Prog Λ) (e σ) : ¬ Reducible p e σ ↔ Irreducible p e σ := by
  simp [Reducible, Irreducible]

@[rocq_alias simuliris.simulation.language.reducible_not_val]
theorem reducible_not_val (p : Prog Λ) (e σ) : Reducible p e σ → toVal e = none := by
  rintro ⟨e', σ', efs, h⟩
  exact val_stuck p e σ e' σ' efs h

@[rocq_alias simuliris.simulation.language.val_irreducible]
theorem val_irreducible (p : Prog Λ) (e σ) (hv : (toVal e).isSome) : Irreducible p e σ := by
  intro e' σ' efs h
  simp [val_stuck p e σ e' σ' efs h] at hv

@[rocq_alias simuliris.simulation.language.of_val_inj]
theorem ofVal_inj : Function.Injective (ofVal (Λ := Λ)) := by
  intro v v' h
  apply Option.some.inj
  rw [← to_of_val v, ← to_of_val v', h]

@[rocq_alias simuliris.simulation.language.not_not_stuck]
theorem not_not_stuck (p : Prog Λ) (e σ) : ¬ NotStuck p e σ ↔ Stuck p e σ := by
  rw [NotStuck, Stuck, ← not_reducible, not_or]
  simp

@[rocq_alias simuliris.simulation.language.fill_not_val]
theorem fill_not_val (K : Λ.ectx) (e) (hn : toVal e = none) : toVal (Λ.fill K e) = none := by
  exact Option.not_isSome_iff_eq_none.mp fun hv =>
    Option.not_isSome_iff_eq_none.mpr hn (fill_val K e hv)

@[rocq_alias simuliris.simulation.language.not_base_reducible]
theorem not_base_reducible (p : Prog Λ) (e σ) :
    ¬ BaseReducible p e σ ↔ BaseIrreducible p e σ := by
  simp [BaseReducible, BaseIrreducible]

@[rocq_alias simuliris.simulation.language.subst_map_closed]
theorem substMap_closed (xs : GMap Ident Λ.val) (e) (h : Λ.freeVars e = ∅) :
    Λ.substMap xs e = e := by
  refine Eq.trans ?_ (substMap_empty e)
  apply substMap_freeVars
  simp [h]

/-- Uniqueness retains composition with the empty context. The mixin assumes
no right unit law for context composition. -/
@[rocq_alias simuliris.simulation.language.base_redex_unique]
theorem base_redex_unique (p : Prog Λ) (K K' e e' σ)
    (heq : Λ.fill K e = Λ.fill K' e') (h : BaseReducible p e σ) (h' : BaseReducible p e' σ) :
    K = Λ.compEctx K' Λ.emptyEctx ∧ e = e' := by
  obtain ⟨e₂, σ₂, efs, hb⟩ := h
  obtain ⟨e₂', σ₂', efs', hb'⟩ := h'
  obtain ⟨K'', rfl⟩ := step_by_val p K' K e' e σ e₂ σ₂ efs heq.symm
    (val_base_stuck p e' σ e₂' σ₂' efs' hb') hb
  rw [← fill_comp] at heq
  obtain rfl := fill_inj K' heq
  rcases base_ctx_step_val p K'' e σ e₂' σ₂' efs' hb' with rfl | hv
  · exact ⟨rfl, (fill_empty e).symm⟩
  · simp [val_base_stuck p e σ e₂ σ₂ efs hb] at hv

@[rocq_alias simuliris.simulation.language.base_prim_step]
theorem base_prim_step (p : Prog Λ) (e₁ σ₁ e₂ σ₂ efs) (h : Λ.baseStep p e₁ σ₁ e₂ σ₂ efs) :
    PrimStep p e₁ σ₁ e₂ σ₂ efs :=
  .step Λ.emptyEctx _ _ _ _ _ _ _ (fill_empty e₁).symm (fill_empty e₂).symm h

@[rocq_alias simuliris.simulation.language.base_step_not_stuck]
theorem base_step_not_stuck (p : Prog Λ) (e σ e' σ' efs) (h : Λ.baseStep p e σ e' σ' efs) :
    NotStuck p e σ :=
  .inr ⟨e', σ', efs, base_prim_step p e σ e' σ' efs h⟩

@[rocq_alias simuliris.simulation.language.fill_prim_step]
theorem fill_prim_step (p : Prog Λ) (K e₁ σ₁ e₂ σ₂ efs) (h : PrimStep p e₁ σ₁ e₂ σ₂ efs) :
    PrimStep p (Λ.fill K e₁) σ₁ (Λ.fill K e₂) σ₂ efs := by
  obtain ⟨K', e₁', e₂', rfl, rfl, hb⟩ := prim_step_inv p e₁ e₂ σ₁ σ₂ efs h
  rw [fill_comp, fill_comp]
  exact .step _ _ _ _ _ _ _ _ rfl rfl hb

@[rocq_alias simuliris.simulation.language.fill_reducible]
theorem fill_reducible (p : Prog Λ) (K e σ) : Reducible p e σ → Reducible p (Λ.fill K e) σ := by
  rintro ⟨e', σ', efs, h⟩
  exact ⟨Λ.fill K e', σ', efs, fill_prim_step p K e σ e' σ' efs h⟩

@[rocq_alias simuliris.simulation.language.base_prim_reducible]
theorem base_prim_reducible (p : Prog Λ) (e σ) : BaseReducible p e σ → Reducible p e σ := by
  rintro ⟨e', σ', efs, h⟩
  exact ⟨e', σ', efs, base_prim_step p e σ e' σ' efs h⟩

@[rocq_alias simuliris.simulation.language.base_prim_fill_reducible]
theorem base_prim_fill_reducible (p : Prog Λ) (e K σ) (h : BaseReducible p e σ) :
    Reducible p (Λ.fill K e) σ :=
  fill_reducible p K e σ (base_prim_reducible p e σ h)

@[rocq_alias simuliris.simulation.language.base_prim_irreducible]
theorem base_prim_irreducible (p : Prog Λ) (e σ) : Irreducible p e σ → BaseIrreducible p e σ := by
  rw [← not_reducible, ← not_base_reducible]
  exact mt (base_prim_reducible p e σ)

@[rocq_alias simuliris.simulation.language.prim_base_step]
theorem prim_base_step (p : Prog Λ) (e σ e' σ' efs) (h : PrimStep p e σ e' σ' efs)
    (hs : SubRedexesAreValues e) : Λ.baseStep p e σ e' σ' efs := by
  obtain ⟨K, e₁, e₂, rfl, rfl, hb⟩ := prim_step_inv p e e' σ σ' efs h
  obtain rfl := hs K e₁ rfl (val_base_stuck p e₁ σ e₂ σ' efs hb)
  rwa [fill_empty, fill_empty]

@[rocq_alias simuliris.simulation.language.prim_base_reducible]
theorem prim_base_reducible (p : Prog Λ) (e σ) (h : Reducible p e σ)
    (hs : SubRedexesAreValues e) : BaseReducible p e σ := by
  obtain ⟨e', σ', efs, hp⟩ := h
  exact ⟨e', σ', efs, prim_base_step p e σ e' σ' efs hp hs⟩

@[rocq_alias simuliris.simulation.language.prim_base_irreducible]
theorem prim_base_irreducible (p : Prog Λ) (e σ) :
    BaseIrreducible p e σ → SubRedexesAreValues e → Irreducible p e σ := by
  rw [← not_reducible, ← not_base_reducible]
  exact fun h hs hr => h (prim_base_reducible p e σ hr hs)

@[rocq_alias simuliris.simulation.language.base_stuck_stuck]
theorem base_stuck_stuck (p : Prog Λ) (e σ) (h : BaseStuck p e σ)
    (hs : SubRedexesAreValues e) : Stuck p e σ :=
  ⟨h.1, prim_base_irreducible p e σ h.2 hs⟩

@[rocq_alias simuliris.simulation.language.base_reducible_prim_step_ctx]
theorem base_reducible_prim_step_ctx (p : Prog Λ) (K e₁ σ₁ e₂ σ₂ efs)
    (hr : BaseReducible p e₁ σ₁) (h : PrimStep p (Λ.fill K e₁) σ₁ e₂ σ₂ efs) :
    ∃ e₂', e₂ = Λ.fill K e₂' ∧ Λ.baseStep p e₁ σ₁ e₂' σ₂ efs := by
  obtain ⟨e₂'', σ₂'', efs', hbK⟩ := hr
  obtain ⟨K', e₁', e₂', heq, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ h
  obtain ⟨K'', rfl⟩ := step_by_val p K K' e₁ e₁' σ₁ e₂' σ₂ efs heq
    (val_base_stuck p e₁ σ₁ e₂'' σ₂'' efs' hbK) hb
  rw [← fill_comp] at heq
  obtain rfl := fill_inj K heq
  refine ⟨Λ.fill K'' e₂', (fill_comp K K'' e₂').symm, ?_⟩
  rcases base_ctx_step_val p K'' e₁' σ₁ e₂'' σ₂'' efs' hbK with rfl | hv
  · rwa [fill_empty, fill_empty]
  · simp [val_base_stuck p e₁' σ₁ e₂' σ₂ efs hb] at hv

@[rocq_alias simuliris.simulation.language.base_reducible_prim_step]
theorem base_reducible_prim_step (p : Prog Λ) (e₁ σ₁ e₂ σ₂ efs)
    (hr : BaseReducible p e₁ σ₁) (h : PrimStep p e₁ σ₁ e₂ σ₂ efs) :
    Λ.baseStep p e₁ σ₁ e₂ σ₂ efs := by
  obtain ⟨e', rfl, hb⟩ := base_reducible_prim_step_ctx p Λ.emptyEctx e₁ σ₁ e₂ σ₂ efs hr
    (by rwa [fill_empty])
  rwa [fill_empty]

@[rocq_alias simuliris.simulation.language.fill_stuck]
theorem fill_stuck (p : Prog Λ) (e σ K) (h : Stuck p e σ) : Stuck p (Λ.fill K e) σ := by
  refine ⟨fill_not_val K e h.1, ?_⟩
  intro e' σ' efs hp
  obtain ⟨Kᵣ, e₁, e₂, heq, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ hp
  obtain ⟨K'', rfl⟩ := step_by_val p K Kᵣ e e₁ σ e₂ σ' efs heq h.1 hb
  rw [← fill_comp] at heq
  obtain rfl := fill_inj K heq
  exact h.2 _ σ' efs (.step K'' _ _ _ _ _ _ _ rfl rfl hb)

@[rocq_alias simuliris.simulation.language.fill_not_stuck]
theorem fill_not_stuck (p : Prog Λ) (e σ K) (h : NotStuck p (Λ.fill K e) σ) :
    NotStuck p e σ := by
  rcases h with hv | ⟨e', σ', efs, hp⟩
  · exact .inl (fill_val K e hv)
  obtain ⟨Kᵣ, e₁, e₂, heq, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ hp
  cases hv : toVal e with
  | some v => exact .inl (by simp [hv])
  | none =>
    obtain ⟨K'', rfl⟩ := step_by_val p K Kᵣ e e₁ σ e₂ σ' efs heq hv hb
    rw [← fill_comp] at heq
    obtain rfl := fill_inj K heq
    exact .inr ⟨_, σ', efs, .step K'' _ _ _ _ _ _ _ rfl rfl hb⟩

@[rocq_alias simuliris.simulation.language.prim_step_call_inv]
theorem prim_step_call_inv (p : Prog Λ) (K f v e' σ σ' efs)
    (h : PrimStep p (Λ.fill K (ofCall f v)) σ e' σ' efs) :
    ∃ fn, p[f]? = some fn ∧ e' = Λ.fill K (Λ.applyFunc fn v) ∧ σ' = σ ∧ efs = [] := by
  obtain ⟨K', e₁, e₂, heq, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ h
  obtain ⟨K'', rfl⟩ := step_by_val p K K' _ e₁ σ e₂ σ' efs heq (toVal_ofCall f v) hb
  rw [← fill_comp] at heq
  have hctx := fill_inj K heq
  have hc := is_call_is_class (Λ.fill K'' e₁) (by rw [of_to_call_flip f v _ hctx]; rfl)
  rcases fill_class K'' e₁ hc with rfl | hv
  · rw [fill_empty] at hctx
    subst e₁
    obtain ⟨fn, hlook, rfl, rfl, rfl⟩ := call_base_step_inv p f v σ _ _ _ hb
    exact ⟨fn, hlook, by rw [← fill_comp, fill_empty], rfl, rfl⟩
  · simp [val_base_stuck p e₁ σ e₂ σ' efs hb] at hv

@[rocq_alias simuliris.simulation.language.val_prim_step]
theorem val_prim_step (p : Prog Λ) (v σ e' σ' efs) : ¬ PrimStep p (ofVal v) σ e' σ' efs := by
  intro h
  obtain ⟨K, e₁, e₂, heq, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ h
  obtain ⟨v₁, hv⟩ := Option.isSome_iff_exists.mp (fill_val K e₁ (by rw [← heq, to_of_val]; rfl))
  rw [← of_to_val e₁ v₁ hv] at hb
  exact val_base_step p v₁ σ e₂ σ' efs hb

@[rocq_alias simuliris.simulation.language.fill_reducible_prim_step]
theorem fill_reducible_prim_step (p : Prog Λ) (e e' σ σ' K efs)
    (hr : Reducible p e σ) (h : PrimStep p (Λ.fill K e) σ e' σ' efs) :
    ∃ e'', e' = Λ.fill K e'' ∧ PrimStep p e σ e'' σ' efs := by
  obtain ⟨e₁, σ₁, efs', hp⟩ := hr
  obtain ⟨K'', e₁'', e₂'', rfl, rfl, hb⟩ := prim_step_inv p _ _ _ _ _ hp
  rw [fill_comp] at h
  obtain ⟨e₁', rfl, hb'⟩ := base_reducible_prim_step_ctx p _ _ _ _ _ _
    ⟨_, _, _, hb⟩ h
  exact ⟨_, (fill_comp K K'' e₁').symm, prim_step' p K'' _ _ _ _ _ hb'⟩

/-! ### Lifting steps to thread pools -/

@[rocq_alias simuliris.simulation.language.tpool]
abbrev TPool (Λ : Language) := List Λ.expr

@[rocq_alias simuliris.simulation.language.pool_step]
inductive PoolStep (p : Prog Λ) : TPool Λ → Λ.state → Nat → TPool Λ → Λ.state → Prop where
  | step (i Tₗ e e' Tᵣ efs σ σ') :
    PrimStep p e σ e' σ' efs → i = Tₗ.length →
    PoolStep p (Tₗ ++ e :: Tᵣ) σ i (Tₗ ++ e' :: (Tᵣ ++ efs)) σ'

attribute [rocq_alias simuliris.simulation.language.Pool_step] PoolStep.step

@[rocq_alias simuliris.simulation.language.pool_steps]
inductive PoolSteps (p : Prog Λ) : TPool Λ → Λ.state → List Nat → TPool Λ → Λ.state → Prop where
  | refl (T σ) : PoolSteps p T σ [] T σ
  | step (T T' T'' σ σ' σ'' i I) :
    PoolStep p T σ i T' σ' → PoolSteps p T' σ' I T'' σ'' →
    PoolSteps p T σ (i :: I) T'' σ''

attribute [rocq_alias simuliris.simulation.language.Pool_steps_refl] PoolSteps.refl
attribute [rocq_alias simuliris.simulation.language.Pool_steps_step] PoolSteps.step

@[rocq_alias simuliris.simulation.language.pool_step_iff]
theorem pool_step_iff (p : Prog Λ) (T σ i T' σ') :
    PoolStep p T σ i T' σ' ↔
    ∃ e e' efs, PrimStep p e σ e' σ' efs ∧ T[i]? = some e ∧ T' = T.set i e' ++ efs := by
  constructor
  · rintro ⟨_, Tₗ, e, e', Tᵣ, efs, _, _, hs, rfl⟩
    refine ⟨e, e', efs, hs, ?_, ?_⟩
    · simp
    · rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.append_assoc]
      rfl
  · rintro ⟨e, e', efs, hs, hlook, rfl⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hlook
    have hT : T.take i ++ e :: T.drop (i + 1) = T := by
      rw [← he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hlen := List.length_take_of_le (Nat.le_of_lt hi)
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hi, List.append_assoc, List.cons_append]
    have hs' := PoolStep.step i (T.take i) e e' (T.drop (i+1)) efs σ σ' hs hlen.symm
    rwa [hT] at hs'

@[rocq_alias simuliris.simulation.language.pool_step_value_preservation]
theorem pool_step_value_preservation (p : Prog Λ) (v : Λ.val) (T σ) (i : Nat) (j T' σ')
    (h : PoolStep p T σ j T' σ') (hv : T[i]? = some (ofVal v)) : T'[i]? = some (ofVal v) := by
  obtain ⟨e₁, e₂, efs, hs, hpre, rfl⟩ := (pool_step_iff p _ _ _ _ _).mp h
  by_cases hij : i = j
  · subst j
    obtain rfl := Option.some.inj (hpre.symm.trans hv)
    exact (val_prim_step p v σ e₂ σ' efs hs).elim
  · have hi := (List.getElem?_eq_some_iff.mp hv).choose
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_ne (Ne.symm hij), hv]

@[rocq_alias simuliris.simulation.language.pool_steps_value_preservation]
theorem pool_steps_value_preservation (p : Prog Λ) (v : Λ.val) (T σ) (i : Nat) (J T' σ')
    (h : PoolSteps p T σ J T' σ') (hv : T[i]? = some (ofVal v)) : T'[i]? = some (ofVal v) := by
  induction h with
  | refl => exact hv
  | step _ _ _ _ _ _ _ _ hs _ ih => exact ih (pool_step_value_preservation p v _ _ i _ _ _ hs hv)

@[rocq_alias simuliris.simulation.language.pool_steps_single]
theorem pool_steps_single (p : Prog Λ) (T σ i T' σ') :
    PoolStep p T σ i T' σ' ↔ PoolSteps p T σ [i] T' σ' := by
  constructor
  · exact fun h => .step _ _ _ _ _ _ _ _ h (.refl _ _)
  · intro h
    cases h with
    | step _ _ _ _ _ _ _ _ hs ht => cases ht; exact hs

@[rocq_alias simuliris.simulation.language.pool_steps_trans]
theorem pool_steps_trans (p : Prog Λ) (T T' T'' σ σ' σ'' I J)
    (h : PoolSteps p T σ I T' σ') (h' : PoolSteps p T' σ' J T'' σ'') :
    PoolSteps p T σ (I ++ J) T'' σ'' := by
  induction h with
  | refl => exact h'
  | step _ _ _ _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ _ _ _ hs (ih h')

/-! ### Threads in a thread pool -/

@[rocq_alias simuliris.simulation.language.threads]
def threads (T : TPool Λ) : GSet Nat := Iris.Std.LawfulSet.ofList (List.range T.length)

@[rocq_alias simuliris.simulation.language.threads_spec]
theorem threads_spec (T : TPool Λ) (i : Nat) : i ∈ threads T ↔ ∃ e, T[i]? = some e := by
  rw [threads, ← Iris.Std.LawfulSet.mem_ofList, List.mem_range]
  constructor
  · exact fun hi => ⟨T[i], List.getElem?_eq_getElem hi⟩
  · rintro ⟨e, h⟩
    exact (List.getElem?_eq_some_iff.mp h).choose

@[rocq_alias simuliris.simulation.language.threads_insert]
theorem threads_insert (T : TPool Λ) (i e) : threads T ⊆ threads (T.set i e) := by
  intro j hj
  obtain ⟨e', h⟩ := (threads_spec T j).mp hj
  apply (threads_spec _ j).mpr
  by_cases hij : i = j
  · subst j
    exact ⟨e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).choose⟩
  · exact ⟨e', by rw [List.getElem?_set_ne hij, h]⟩

@[rocq_alias simuliris.simulation.language.threads_app]
theorem threads_app (T T' : TPool Λ) : threads T ⊆ threads (T ++ T') := by
  intro j hj
  obtain ⟨e, h⟩ := (threads_spec T j).mp hj
  exact (threads_spec _ j).mpr ⟨e, (List.getElem?_append_left
    (List.getElem?_eq_some_iff.mp h).choose).trans h⟩

@[rocq_alias simuliris.simulation.language.threads_prim_step]
theorem threads_prim_step (e' : Λ.expr) (T' : TPool Λ) (i) (T : TPool Λ) :
    threads T ⊆ threads (T.set i e' ++ T') := by
  intro j hj
  exact threads_app _ T' j (threads_insert T i e' j hj)

@[rocq_alias simuliris.simulation.language.threads_pool_step]
theorem threads_pool_step (p : Prog Λ) (T σ i T' σ') (h : PoolStep p T σ i T' σ') :
    threads T ⊆ threads T' := by
  obtain ⟨_, e', efs, _, _, rfl⟩ := (pool_step_iff p _ _ _ _ _).mp h
  exact threads_prim_step e' efs i T

@[rocq_alias simuliris.simulation.language.threads_pool_steps]
theorem threads_pool_steps (p : Prog Λ) (T σ I T' σ') (h : PoolSteps p T σ I T' σ') :
    threads T ⊆ threads T' := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ _ _ _ _ _ _ _ hs _ ih =>
    intro j hj
    exact ih j (threads_pool_step p _ _ _ _ _ hs j hj)

/-! ### Reaching stuck states and safety -/

@[rocq_alias simuliris.simulation.language.not_stuck_pool]
def NotStuckPool (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) : Prop :=
  ∀ e (i : Nat), T[i]? = some e → NotStuck p e σ

@[rocq_alias simuliris.simulation.language.pool_safe]
def PoolSafe (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) : Prop :=
  ∀ T' σ' I, PoolSteps p T σ I T' σ' → NotStuckPool p T' σ'

@[rocq_alias simuliris.simulation.language.stuck_pool]
def StuckPool (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) : Prop :=
  ∃ e, ∃ i : Nat, T[i]? = some e ∧ Stuck p e σ

@[rocq_alias simuliris.simulation.language.pool_reach_stuck]
def PoolReachStuck (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) : Prop :=
  ∃ T' σ' I, PoolSteps p T σ I T' σ' ∧ StuckPool p T' σ'

@[rocq_alias simuliris.simulation.language.stuck_pool_not_not_stuck_pool]
theorem stuck_pool_not_not_stuck_pool (p : Prog Λ) (T σ) :
    StuckPool p T σ → ¬ NotStuckPool p T σ := by
  rintro ⟨e, i, hlook, hn, hirr⟩ h
  rcases h e i hlook with hv | hr
  · simp [hn] at hv
  · exact (not_reducible p e σ).mpr hirr hr

@[rocq_alias simuliris.simulation.language.pool_reach_stuck_not_safe]
theorem pool_reach_stuck_not_safe (p : Prog Λ) (T σ) :
    PoolReachStuck p T σ → ¬ PoolSafe p T σ := by
  rintro ⟨T', σ', I, hs, hst⟩ h
  exact stuck_pool_not_not_stuck_pool p T' σ' hst (h T' σ' I hs)

@[rocq_alias simuliris.simulation.language.pool_step_singleton]
theorem pool_step_singleton (p : Prog Λ) (e σ i σ' T) :
    PoolStep p [e] σ i T σ' ↔
    ∃ e' efs, PrimStep p e σ e' σ' efs ∧ T = e' :: efs ∧ i = 0 := by
  rw [pool_step_iff]
  cases i <;> simp
  constructor
  · rintro ⟨_, e', efs, hs, rfl, hT⟩
    exact ⟨e', efs, hs, hT⟩
  · rintro ⟨e', efs, hs, hT⟩
    exact ⟨_, e', efs, hs, rfl, hT⟩

@[rocq_alias simuliris.simulation.language.pool_steps_values]
theorem pool_steps_values (p : Prog Λ) (T σ I T' σ') (h : PoolSteps p T σ I T' σ')
    (hv : ∀ e, e ∈ T → (toVal e).isSome) : T' = T ∧ σ = σ' ∧ I = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step _ _ _ _ _ _ _ _ hs _ =>
    obtain ⟨e, _, _, hp, hlook, _⟩ := (pool_step_iff p _ _ _ _ _).mp hs
    exact (val_irreducible p e _ (hv e (List.mem_of_getElem? hlook)) _ _ _ hp).elim

@[rocq_alias simuliris.simulation.language.pool_step_fill_context]
theorem pool_step_fill_context (p : Prog Λ) (e K) (i : Nat) (j σ σ' T T')
    (hs : PoolStep p T σ j T' σ') (h : T[i]? = some e) :
    ∃ e', T'[i]? = some e' ∧
      PoolStep p (T.set i (Λ.fill K e)) σ j (T'.set i (Λ.fill K e')) σ' := by
  obtain ⟨e₁, e₂, efs, hp, hlook, rfl⟩ := (pool_step_iff p _ _ _ _ _).mp hs
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  have hi' : i < (T.set j e₂).length := by simpa using hi
  by_cases hij : i = j
  · subst j
    have he₂ : (T.set i e₂)[i]? = some e₂ := List.getElem?_set_self hi
    refine ⟨e₂, (List.getElem?_append_left hi').trans he₂, ?_⟩
    rw [List.set_append_left _ _ hi', List.set_set]
    obtain rfl := Option.some.inj (hlook.symm.trans h)
    apply (pool_step_iff p _ _ _ _ _).mpr
    exact ⟨_, _, efs, fill_prim_step p K _ _ _ _ _ hp, List.getElem?_set_self hi,
      by rw [List.set_set]⟩
  · refine ⟨e, ?_, ?_⟩
    · rw [List.getElem?_append_left hi', List.getElem?_set_ne (Ne.symm hij), h]
    · rw [List.set_append_left _ _ hi', List.set_comm _ _ (Ne.symm hij)]
      exact (pool_step_iff p _ _ _ _ _).mpr
        ⟨e₁, e₂, efs, hp, by rw [List.getElem?_set_ne hij, hlook], rfl⟩

@[rocq_alias simuliris.simulation.language.pool_steps_fill_context]
theorem pool_steps_fill_context (p : Prog Λ) (e K) (i : Nat) (I σ σ' T T')
    (hs : PoolSteps p T σ I T' σ') (h : T[i]? = some e) :
    ∃ e', T'[i]? = some e' ∧
      PoolSteps p (T.set i (Λ.fill K e)) σ I (T'.set i (Λ.fill K e')) σ' := by
  induction hs generalizing e with
  | refl => exact ⟨e, h, .refl _ _⟩
  | step _ _ _ _ _ _ _ _ hs _ ih =>
    obtain ⟨e', h', hs'⟩ := pool_step_fill_context p e K i _ _ _ _ _ hs h
    obtain ⟨e'', h'', hs''⟩ := ih e' h'
    exact ⟨e'', h'', .step _ _ _ _ _ _ _ _ hs' hs''⟩

@[rocq_alias simuliris.simulation.language.pool_steps_safe]
theorem pool_steps_safe (p : Prog Λ) (T I T' σ σ') (hs : PoolSteps p T σ I T' σ')
    (h : PoolSafe p T σ) : PoolSafe p T' σ' :=
  fun T'' σ'' J hs' => h T'' σ'' (I ++ J) (pool_steps_trans p _ _ _ _ _ _ _ _ hs hs')

@[rocq_alias simuliris.simulation.language.pool_safe_insert_fill]
theorem pool_safe_insert_fill (p : Prog Λ) (T : TPool Λ) (i : Nat) (e σ K)
    (h : T[i]? = some e) (hsafe : PoolSafe p (T.set i (Λ.fill K e)) σ) :
    PoolSafe p T σ := by
  intro T' σ' I hs
  obtain ⟨e', h', hs'⟩ := pool_steps_fill_context p e K i I σ σ' T T' hs h
  intro e'' j h''
  by_cases hij : i = j
  · subst j
    obtain rfl := Option.some.inj (h''.symm.trans h')
    exact fill_not_stuck p _ σ' K (hsafe _ _ _ hs' _ i
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp h').choose))
  · exact hsafe _ _ _ hs' e'' j (by rw [List.getElem?_set_ne hij, h''])

@[rocq_alias simuliris.simulation.language.fill_reach_stuck_pool]
theorem fill_reach_stuck_pool (p : Prog Λ) (T : TPool Λ) (i : Nat) (e σ K)
    (h : T[i]? = some e) (hr : PoolReachStuck p T σ) :
    PoolReachStuck p (T.set i (Λ.fill K e)) σ := by
  obtain ⟨T', σ', I, hs, e'', j, h'', hst⟩ := hr
  obtain ⟨e', h', hs'⟩ := pool_steps_fill_context p e K i I σ σ' T T' hs h
  refine ⟨_, σ', I, hs', ?_⟩
  by_cases hij : i = j
  · subst j
    obtain rfl := Option.some.inj (h''.symm.trans h')
    exact ⟨_, i, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h').choose,
      fill_stuck p _ σ' K hst⟩
  · exact ⟨e'', j, by rw [List.getElem?_set_ne hij, h''], hst⟩

@[rocq_alias simuliris.simulation.language.pool_steps_reach_stuck]
theorem pool_steps_reach_stuck (p : Prog Λ) (T I T' σ σ')
    (hs : PoolSteps p T σ I T' σ') (hr : PoolReachStuck p T' σ') : PoolReachStuck p T σ := by
  obtain ⟨T'', σ'', J, hs', hst⟩ := hr
  exact ⟨T'', σ'', I ++ J, pool_steps_trans p _ _ _ _ _ _ _ _ hs hs', hst⟩

@[rocq_alias simuliris.simulation.language.pool_safe_call_in_prg]
theorem pool_safe_call_in_prg (p : Prog Λ) (K T T') (i : Nat) (I σ σ' f v)
    (hsafe : PoolSafe p T σ) (hs : PoolSteps p T σ I T' σ')
    (h : T'[i]? = some (Λ.fill K (ofCall f v))) : ∃ fn, p[f]? = some fn := by
  cases hlook : p[f]? with
  | some fn => exact ⟨fn, rfl⟩
  | none =>
    rcases fill_not_stuck p _ _ K (hsafe _ _ _ hs _ i h) with hv | ⟨e'', σ'', efs, hp⟩
    · simp at hv
    · obtain ⟨fn, hfn, _⟩ := prim_step_call_inv p Λ.emptyEctx f v e'' σ' σ'' efs
        (by rwa [fill_empty])
      simp [hlook] at hfn

/-! ### Sub-pools -/

open scoped List

@[rocq_alias simuliris.simulation.language.pool_step_sub_pool]
theorem pool_step_sub_pool (p : Prog Λ) (T₁ T₁' : TPool Λ) (σ : Λ.state) (i : Nat)
    (T₂ : TPool Λ) (σ' : Λ.state) (hs : PoolStep p T₁ σ i T₁' σ') (hsub : T₁ <+~ T₂) :
    ∃ (T₂' : TPool Λ) (j : Nat), T₁' <+~ T₂' ∧ PoolStep p T₂ σ j T₂' σ' := by
  obtain ⟨e, e', efs, hp, hlook, rfl⟩ := (pool_step_iff p _ _ _ _ _).mp hs
  obtain ⟨j, hlook'⟩ := hsub.lookup hlook
  refine ⟨T₂.set j e' ++ efs, j, ?_, (pool_step_iff p _ _ _ _ _).mpr
    ⟨e, e', efs, hp, hlook', rfl⟩⟩
  exact (List.subperm_append_right efs).mpr (hsub.set hlook hlook' e')

@[rocq_alias simuliris.simulation.language.pool_steps_sub_pool]
theorem pool_steps_sub_pool (p : Prog Λ) (T₁ T₁' : TPool Λ) (σ : Λ.state) (I : List Nat)
    (T₂ : TPool Λ) (σ' : Λ.state) (hs : PoolSteps p T₁ σ I T₁' σ') (hsub : T₁ <+~ T₂) :
    ∃ (T₂' : TPool Λ) (J : List Nat), T₁' <+~ T₂' ∧ PoolSteps p T₂ σ J T₂' σ' := by
  induction hs generalizing T₂ with
  | refl => exact ⟨T₂, [], hsub, .refl _ _⟩
  | step _ _ _ _ _ _ _ _ hs _ ih =>
    obtain ⟨T₂', j, hsub', hs'⟩ := pool_step_sub_pool p _ _ _ _ _ _ hs hsub
    obtain ⟨T₂'', J, hsub'', hs''⟩ := ih T₂' hsub'
    exact ⟨T₂'', j :: J, hsub'', .step _ _ _ _ _ _ _ _ hs' hs''⟩

@[rocq_alias simuliris.simulation.language.pool_safe_sub_pool]
theorem pool_safe_sub_pool (p : Prog Λ) (T₁ T₂ : TPool Λ) (σ : Λ.state)
    (hsafe : PoolSafe p T₂ σ) (hsub : T₁ <+~ T₂) : PoolSafe p T₁ σ := by
  intro T' σ' I hs e i hlook
  obtain ⟨T₂', J, hsub', hs'⟩ := pool_steps_sub_pool p _ _ _ _ _ _ hs hsub
  obtain ⟨j, hlook'⟩ := hsub'.lookup hlook
  exact hsafe T₂' σ' J hs' e j hlook'

@[rocq_alias simuliris.simulation.language.pool_reach_stuck_sub_pool]
theorem pool_reach_stuck_sub_pool (p : Prog Λ) (T₁ T₂ : TPool Λ) (σ : Λ.state)
    (hr : PoolReachStuck p T₁ σ) (hsub : T₁ <+~ T₂) : PoolReachStuck p T₂ σ := by
  obtain ⟨T₁', σ', I, hs, e, i, hlook, hst⟩ := hr
  obtain ⟨T₂', J, hsub', hs'⟩ := pool_steps_sub_pool p _ _ _ _ _ _ hs hsub
  obtain ⟨j, hlook'⟩ := hsub'.lookup hlook
  exact ⟨T₂', σ', J, hs', e, j, hlook', hst⟩

/-! ### Single-thread versions -/

@[rocq_alias simuliris.simulation.language.reach_stuck]
def ReachStuck (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) := PoolReachStuck p [e] σ

@[rocq_alias simuliris.simulation.language.safe]
def Safe (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) := PoolSafe p [e] σ

@[rocq_alias simuliris.simulation.language.step_no_fork]
def StepNoFork (p : Prog Λ) (e σ e' σ') := PrimStep p e σ e' σ' []

@[rocq_alias simuliris.simulation.language.steps_no_fork]
inductive StepsNoFork (p : Prog Λ) : Λ.expr → Λ.state → Λ.expr → Λ.state → Prop where
  | refl (e σ) : StepsNoFork p e σ e σ
  | step (e e' e'' σ σ' σ'') :
    StepNoFork p e σ e' σ' → StepsNoFork p e' σ' e'' σ'' → StepsNoFork p e σ e'' σ''

attribute [rocq_alias simuliris.simulation.language.no_forks_refl] StepsNoFork.refl
attribute [rocq_alias simuliris.simulation.language.no_forks_step] StepsNoFork.step

@[rocq_alias simuliris.simulation.language.pool_safe_threads_safe]
theorem pool_safe_threads_safe (p : Prog Λ) (T σ) (i : Nat) (e)
    (hsafe : PoolSafe p T σ) (h : T[i]? = some e) : Safe p e σ :=
  pool_safe_sub_pool p [e] T σ hsafe (List.singleton_sublist.mpr (List.mem_of_getElem? h)).subperm

@[rocq_alias simuliris.simulation.language.pool_reach_stuck_reach_stuck]
theorem pool_reach_stuck_reach_stuck (p : Prog Λ) (e σ) (i : Nat) (T : TPool Λ)
    (hr : ReachStuck p e σ) (h : T[i]? = some e) : PoolReachStuck p T σ :=
  pool_reach_stuck_sub_pool p [e] T σ hr
    (List.singleton_sublist.mpr (List.mem_of_getElem? h)).subperm

@[rocq_alias simuliris.simulation.language.stuck_reach_stuck]
theorem stuck_reach_stuck (p : Prog Λ) (e σ) (h : Stuck p e σ) : ReachStuck p e σ :=
  ⟨[e], σ, [], .refl _ _, e, 0, rfl, h⟩

@[rocq_alias simuliris.simulation.language.fill_no_fork]
theorem fill_no_fork (p : Prog Λ) (e e' σ σ' K) (h : StepNoFork p e σ e' σ') :
    StepNoFork p (Λ.fill K e) σ (Λ.fill K e') σ' :=
  fill_prim_step p K e σ e' σ' [] h

@[rocq_alias simuliris.simulation.language.fill_no_forks]
theorem fill_no_forks (p : Prog Λ) (e e' σ σ' K) (h : StepsNoFork p e σ e' σ') :
    StepsNoFork p (Λ.fill K e) σ (Λ.fill K e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | step _ _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ _ (fill_no_fork p _ _ _ _ K hs) ih

@[rocq_alias simuliris.simulation.language.fill_reach_stuck]
theorem fill_reach_stuck (p : Prog Λ) (e σ K) (h : ReachStuck p e σ) :
    ReachStuck p (Λ.fill K e) σ :=
  fill_reach_stuck_pool p [e] 0 e σ K rfl h

@[rocq_alias simuliris.simulation.language.fill_safe]
theorem fill_safe (p : Prog Λ) (e σ K) (h : Safe p (Λ.fill K e) σ) : Safe p e σ :=
  pool_safe_insert_fill p [e] 0 e σ K rfl h

@[rocq_alias simuliris.simulation.language.no_forks_pool_steps_single_thread]
theorem no_forks_pool_steps_single_thread (p : Prog Λ) (e σ e' σ') (h : StepsNoFork p e σ e' σ') :
    ∃ I, PoolSteps p [e] σ I [e'] σ' := by
  induction h with
  | refl => exact ⟨[], .refl _ _⟩
  | step _ e' _ _ _ _ hs _ ih =>
    obtain ⟨I, hI⟩ := ih
    exact ⟨0 :: I, .step _ _ _ _ _ _ _ _
      ((pool_step_singleton p _ _ _ _ _).mpr ⟨e', [], hs, rfl, rfl⟩) hI⟩

@[rocq_alias simuliris.simulation.language.prim_step_pool_step]
theorem prim_step_pool_step (T : TPool Λ) (i : Nat) (p : Prog Λ) (e σ e' σ' efs)
    (h : PrimStep p e σ e' σ' efs) (hlook : T[i]? = some e) :
    PoolStep p T σ i (T.set i e' ++ efs) σ' :=
  (pool_step_iff p _ _ _ _ _).mpr ⟨e, e', efs, h, hlook, rfl⟩

@[rocq_alias simuliris.simulation.language.no_fork_pool_step]
theorem no_fork_pool_step (T : TPool Λ) (i : Nat) (p : Prog Λ) (e σ e' σ')
    (h : StepNoFork p e σ e' σ') (hlook : T[i]? = some e) : PoolStep p T σ i (T.set i e') σ' := by
  simpa using prim_step_pool_step T i p e σ e' σ' [] h hlook

open Iris.Std (LawfulSet)

@[rocq_alias simuliris.simulation.language.no_forks_pool_steps]
theorem no_forks_pool_steps (T : TPool Λ) (i : Nat) (p : Prog Λ) (e σ e' σ')
    (h : StepsNoFork p e σ e' σ') (hlook : T[i]? = some e) :
    ∃ I, PoolSteps p T σ I (T.set i e') σ' ∧ (LawfulSet.ofList I : GSet Nat) ⊆ {i} := by
  induction h generalizing T with
  | refl =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hlook
    rw [List.set_getElem_self]
    refine ⟨[], .refl _ _, ?_⟩
    intro j hj
    simp at hj
  | step e e' e'' σ σ' σ'' hs _ ih =>
    have hp := no_fork_pool_step T i p e σ e' σ' hs hlook
    obtain ⟨I, hI, hsub⟩ := ih (T.set i e')
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hlook).choose)
    rw [List.set_set] at hI
    refine ⟨i :: I, .step _ _ _ _ _ _ _ _ hp hI, ?_⟩
    intro j hj
    rcases List.mem_cons.mp (LawfulSet.mem_ofList.mpr hj) with rfl | hj
    · exact LawfulSet.mem_singleton.mpr rfl
    · exact hsub j (LawfulSet.mem_ofList.mp hj)

@[rocq_alias simuliris.simulation.language.no_forks_then_prim_step_pool_steps]
theorem no_forks_then_prim_step_pool_steps (T : TPool Λ) (i : Nat) (p : Prog Λ)
    (e σ e' σ' e'' σ'' efs) (h : StepsNoFork p e σ e' σ') (hp : PrimStep p e' σ' e'' σ'' efs)
    (hlook : T[i]? = some e) :
    ∃ I, PoolSteps p T σ I (T.set i e'' ++ efs) σ'' ∧ (LawfulSet.ofList I : GSet Nat) = {i} := by
  obtain ⟨I, hI, hsub⟩ := no_forks_pool_steps T i p _ _ _ _ h hlook
  refine ⟨I ++ [i], pool_steps_trans p _ _ _ _ _ _ _ _ hI ?_, ?_⟩
  · apply (pool_steps_single p _ _ i _ _).mp
    rw [← List.set_set e' (l := T) (i := i) (b := e'')]
    exact prim_step_pool_step _ i p _ _ _ _ _ hp
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hlook).choose)
  · apply LawfulSet.ext
    intro j
    rw [← LawfulSet.mem_ofList, List.mem_append, List.mem_singleton, LawfulSet.mem_singleton]
    exact ⟨fun h => h.elim (fun hj => LawfulSet.mem_singleton.mp
      (hsub j (LawfulSet.mem_ofList.mp hj))) id, .inr⟩

@[rocq_alias simuliris.simulation.language.pool_reach_stuck_no_forks]
theorem pool_reach_stuck_no_forks (π : Nat) (p : Prog Λ) (T : TPool Λ) (e e' σ σ')
    (h : T[π]? = some e) (hs : StepsNoFork p e σ e' σ') (hr : PoolReachStuck p (T.set π e') σ') :
    PoolReachStuck p T σ := by
  obtain ⟨I, hI, _⟩ := no_forks_pool_steps T π p _ _ _ _ hs h
  exact pool_steps_reach_stuck p T I _ _ _ hI hr

@[rocq_alias simuliris.simulation.language.pool_safe_no_forks]
theorem pool_safe_no_forks (p : Prog Λ) (T e σ) (i : Nat) (e' σ')
    (hsafe : PoolSafe p T σ) (h : T[i]? = some e) (hs : StepsNoFork p e σ e' σ') :
    PoolSafe p (T.set i e') σ' := by
  obtain ⟨I, hI, _⟩ := no_forks_pool_steps T i p _ _ _ _ hs h
  exact pool_steps_safe p T I _ _ _ hI hsafe

@[rocq_alias simuliris.simulation.language.safe_call_in_prg]
theorem safe_call_in_prg (p : Prog Λ) (K e σ σ' f v)
    (hsafe : Safe p e σ) (hs : StepsNoFork p e σ (Λ.fill K (ofCall f v)) σ') :
    ∃ fn, p[f]? = some fn := by
  obtain ⟨I, hI⟩ := no_forks_pool_steps_single_thread p _ _ _ _ hs
  exact pool_safe_call_in_prg p K _ _ 0 I σ σ' f v hsafe hI rfl

@[rocq_alias simuliris.simulation.language.no_forks_val]
theorem no_forks_val (p : Prog Λ) (v σ e' σ') (h : StepsNoFork p (ofVal v) σ e' σ') :
    e' = ofVal v ∧ σ' = σ := by
  obtain ⟨I, hI⟩ := no_forks_pool_steps_single_thread p _ _ _ _ h
  obtain ⟨he, hσ, _⟩ := pool_steps_values p _ _ I _ _ hI (by simp)
  exact ⟨by simpa using he, hσ.symm⟩

@[rocq_alias simuliris.simulation.language.val_safe]
theorem val_safe (p : Prog Λ) (v σ) : Safe p (ofVal v) σ := by
  intro T' σ' I hs e i h
  obtain ⟨rfl, rfl, rfl⟩ := pool_steps_values p _ _ I _ _ hs (by simp)
  cases i with
  | zero =>
    obtain rfl := Option.some.inj h
    exact .inl (by simp)
  | succ => simp at h

@[rocq_alias simuliris.simulation.language.reach_stuck_no_forks]
theorem reach_stuck_no_forks (p : Prog Λ) (e σ e' σ') (hr : ReachStuck p e' σ')
    (h : StepsNoFork p e σ e' σ') : ReachStuck p e σ := by
  obtain ⟨T'', σ'', I, hs, hst⟩ := hr
  obtain ⟨J, hJ⟩ := no_forks_pool_steps_single_thread p _ _ _ _ h
  exact ⟨T'', σ'', J ++ I, pool_steps_trans p _ _ _ _ _ _ _ _ hJ hs, hst⟩

@[rocq_alias simuliris.simulation.language.safe_no_forks]
theorem safe_no_forks (p : Prog Λ) (e σ e' σ') (hsafe : Safe p e σ)
    (h : StepsNoFork p e σ e' σ') : Safe p e' σ' := by
  obtain ⟨J, hJ⟩ := no_forks_pool_steps_single_thread p _ _ _ _ h
  intro T'' σ'' I hs e'' i hlook
  exact hsafe T'' σ'' (J ++ I) (pool_steps_trans p _ _ _ _ _ _ _ _ hJ hs) e'' i hlook

@[rocq_alias simuliris.simulation.language.no_forks_trans]
theorem no_forks_trans (p : Prog Λ) (e σ e' σ' e'' σ'') (h : StepsNoFork p e σ e' σ')
    (h' : StepsNoFork p e' σ' e'' σ'') : StepsNoFork p e σ e'' σ'' := by
  induction h with
  | refl => exact h'
  | step _ _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ _ hs (ih h')

@[rocq_alias simuliris.simulation.language.no_forks_inv_r]
theorem no_forks_inv_r (p : Prog Λ) (e σ e' σ') (h : StepsNoFork p e σ e' σ') :
    (e' = e ∧ σ' = σ) ∨ ∃ e'' σ'', StepsNoFork p e σ e'' σ'' ∧ StepNoFork p e'' σ'' e' σ' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step _ _ _ _ _ _ hs _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨e₃, σ₃, ht, hlast⟩
    · exact .inr ⟨_, _, .refl _ _, hs⟩
    · exact .inr ⟨e₃, σ₃, .step _ _ _ _ _ _ hs ht, hlast⟩

end Language

section SafeReach

/-- A postcondition that ignores an enclosing evaluation context. -/
@[rocq_alias simuliris.simulation.language.post_in_ectx]
def PostInEctx (Φ : Λ.expr → Λ.state → Prop) (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∃ K e', e = Λ.fill K e' ∧ Φ e' σ

@[rocq_alias simuliris.simulation.language.post_in_ectx_intro]
theorem post_in_ectx_intro (Φ : Λ.expr → Λ.state → Prop) (e σ) (h : Φ e σ) :
    PostInEctx Φ e σ :=
  ⟨Λ.emptyEctx, e, (fill_empty e).symm, h⟩

@[rocq_alias simuliris.simulation.language.post_in_ectx_mono]
theorem post_in_ectx_mono (Φ₁ Φ₂ : Λ.expr → Λ.state → Prop) (e σ)
    (h : PostInEctx Φ₁ e σ) (hm : ∀ e σ, Φ₁ e σ → Φ₂ e σ) : PostInEctx Φ₂ e σ := by
  obtain ⟨K, e', he, hp⟩ := h
  exact ⟨K, e', he, hm e' σ hp⟩

/-- From a safe configuration a sequence of steps without forks can reach Φ. -/
@[rocq_alias simuliris.simulation.language.safe_reach]
def SafeReach (p : Prog Λ) (e : Λ.expr) (σ : Λ.state) (Φ : Λ.expr → Λ.state → Prop) : Prop :=
  Safe p e σ → ∃ e' σ', StepsNoFork p e σ e' σ' ∧ Φ e' σ'

@[rocq_alias simuliris.simulation.language.safe_reach_refl]
theorem safe_reach_refl (p : Prog Λ) (e σ) (Φ : Λ.expr → Λ.state → Prop) (h : Φ e σ) :
    SafeReach p e σ Φ :=
  fun _ => ⟨e, σ, .refl _ _, h⟩

@[rocq_alias simuliris.simulation.language.safe_reach_mono]
theorem safe_reach_mono (p : Prog Λ) (e σ) (Φ₁ Φ₂ : Λ.expr → Λ.state → Prop)
    (h : SafeReach p e σ Φ₁) (hm : ∀ e σ, Φ₁ e σ → Φ₂ e σ) : SafeReach p e σ Φ₂ := by
  intro hsafe
  obtain ⟨e', σ', hs, hp⟩ := h hsafe
  exact ⟨e', σ', hs, hm e' σ' hp⟩

@[rocq_alias simuliris.simulation.language.safe_reach_no_forks]
theorem safe_reach_no_forks (p : Prog Λ) (e σ e' σ') (Φ : Λ.expr → Λ.state → Prop)
    (hs : StepsNoFork p e σ e' σ') (h : SafeReach p e' σ' Φ) : SafeReach p e σ Φ := by
  intro hsafe
  obtain ⟨e'', σ'', hs', hp⟩ := h (safe_no_forks p _ _ _ _ hsafe hs)
  exact ⟨e'', σ'', no_forks_trans p _ _ _ _ _ _ hs hs', hp⟩

@[rocq_alias simuliris.simulation.language.safe_reach_step]
theorem safe_reach_step (p : Prog Λ) (e σ e' σ') (Φ : Λ.expr → Λ.state → Prop)
    (hs : PrimStep p e σ e' σ' []) (h : SafeReach p e' σ' Φ) : SafeReach p e σ Φ :=
  safe_reach_no_forks p e σ e' σ' Φ (.step _ _ _ _ _ _ hs (.refl _ _)) h

@[rocq_alias simuliris.simulation.language.safe_reach_base_step]
theorem safe_reach_base_step (p : Prog Λ) (e σ e' σ') (Φ : Λ.expr → Λ.state → Prop)
    (hs : Λ.baseStep p e σ e' σ' []) (h : SafeReach p e' σ' Φ) : SafeReach p e σ Φ :=
  safe_reach_step p e σ e' σ' Φ (base_prim_step p _ _ _ _ _ hs) h

@[rocq_alias simuliris.simulation.language.fill_safe_reach]
theorem fill_safe_reach (p : Prog Λ) (e σ Φ K)
    (h : SafeReach p e σ (PostInEctx Φ)) : SafeReach p (Λ.fill K e) σ (PostInEctx Φ) := by
  intro hsafe
  obtain ⟨e', σ', hs, K', e'', rfl, hp⟩ := h (fill_safe p e σ K hsafe)
  exact ⟨_, σ', fill_no_forks p _ _ _ _ K hs, _, e'', fill_comp K K' e'', hp⟩

@[rocq_alias simuliris.simulation.language.safe_reach_bind]
theorem safe_reach_bind (p : Prog Λ) (e σ Φ K)
    (h : SafeReach p e σ fun e' σ' => SafeReach p (Λ.fill K e') σ' Φ) :
    SafeReach p (Λ.fill K e) σ Φ := by
  intro hsafe
  obtain ⟨e', σ', hs, h'⟩ := h (fill_safe p e σ K hsafe)
  have hfill := fill_no_forks p _ _ _ _ K hs
  obtain ⟨e'', σ'', hs', hp⟩ := h' (safe_no_forks p _ _ _ _ hsafe hfill)
  exact ⟨e'', σ'', no_forks_trans p _ _ _ _ _ _ hfill hs', hp⟩

@[rocq_alias simuliris.simulation.language.pool_safe_safe_reach]
theorem pool_safe_safe_reach (π : Nat) (p : Prog Λ) (T e σ Φ K)
    (hsafe : PoolSafe p T σ) (hlook : T[π]? = some (Λ.fill K e)) (h : SafeReach p e σ Φ) :
    ∃ e' σ', Φ e' σ' ∧ PoolSafe p (T.set π (Λ.fill K e')) σ' := by
  have he := fill_safe p e σ K (pool_safe_threads_safe p T σ π _ hsafe hlook)
  obtain ⟨e', σ', hs, hp⟩ := h he
  exact ⟨e', σ', hp, pool_safe_no_forks p _ _ _ π _ _ hsafe hlook
    (fill_no_forks p _ _ _ _ K hs)⟩

@[rocq_alias simuliris.simulation.language.pool_safe_safe_reach_stuck]
theorem pool_safe_safe_reach_stuck (π : Nat) (p : Prog Λ) (T e σ Φ)
    (hsafe : PoolSafe p T σ) (hlook : T[π]? = some e) (h : SafeReach p e σ Φ)
    (hp : ∀ e' σ', Φ e' σ' → PoolSafe p (T.set π e') σ' → PoolReachStuck p (T.set π e') σ') :
    PoolReachStuck p T σ := by
  obtain ⟨e', σ', hs, hΦ⟩ := h (pool_safe_threads_safe p T σ π _ hsafe hlook)
  apply pool_reach_stuck_no_forks π p T e e' σ σ' hlook hs
  exact hp e' σ' hΦ (pool_safe_no_forks p T e σ π e' σ' hsafe hlook hs)

end SafeReach

/-! ### Discrete OFEs -/

open Iris
variable {SI : Type _} [SIdx SI]
local stepindex SI

@[rocq_alias simuliris.simulation.language.exprO]
abbrev exprO {Λ : Language} : OFE Λ.expr := OFE.ofDiscrete Λ.expr

@[rocq_alias simuliris.simulation.language.expr_equiv]
instance exprEquiv {Λ : Language} : OFE Λ.expr := exprO (Λ := Λ)

instance exprDiscrete : OFE.Discrete Λ.expr := ⟨fun h => h⟩

@[rocq_alias simuliris.simulation.language.thread_idO]
abbrev threadIdO : OFE ThreadId := OFE.ofDiscrete ThreadId

@[rocq_alias simuliris.simulation.language.thread_id_equiv]
scoped instance threadIdEquiv : OFE ThreadId := threadIdO

scoped instance threadIdDiscrete : OFE.Discrete ThreadId := ⟨fun h => h⟩

end Simuliris
