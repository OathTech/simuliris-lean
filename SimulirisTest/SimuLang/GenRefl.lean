module

import Simuliris.SimuLang.GenRefl

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
variable (R : Loc → Loc → IProp GF) (T : ThreadId → IProp GF)
local stepindex Nat
local bi (IProp GF)
local notation "rel" => genLogRel (Λ := simpLang) (genValRel R) T

-- A single-use substitution does not require persistent locations.
private theorem negVar (x : Ident) :
    ⊢ rel (.unOp .neg (.var x)) (.unOp .neg (.var x)) := by
  iapply logRel_unOp
  iapply logRel_var

variable [∀ t s, Persistent (R t s)]

private theorem matchUnderBinder (x : Binder) (e : Expr) :
    ⊢ rel e e -∗ rel (.match_ (.injL e) x e .anon e) (.match_ (.injL e) x e .anon e) := by
  iintro #He
  iapply logRel_match $$ [] He He
  iapply logRel_injL $$ He

private theorem compareAfterLoad (e : Expr) (o : Order)
    (hf : LocRelFuncLaw R) (hi : LocRelInjLaw R) (hs : LocRelOffsetLaw R)
    (hl : ∀ (lₜ lₛ : Loc) π (Ψ : Expr → Expr → IProp GF), ⊢ T π -∗ R lₜ lₛ -∗
      (∀ v w, T π -∗ genValRel R v w -∗ simExpr (Λ := simpLang) Ψ π (.val v) (.val w)) -∗
      simExpr (Λ := simpLang) Ψ π (.load o sl(#lₜ)) (.load o sl(#lₛ))) :
    ⊢ rel e e -∗ rel (.binOp .eq (.load o e) e) (.binOp .eq (.load o e) e) := by
  iintro #He
  iapply logRel_binOp R T _ _ _ _ _ hf hi hs $$ [] He
  iapply logRel_load R T o _ _ hl $$ He

#print axioms genLogRel_func
#print axioms valWf_sound
#print axioms genValRel_valIsUnboxed
#print axioms logRel_call
#print axioms logRel_let
#print axioms logRel_binOp
#print axioms logRel_while
#print axioms logRel_match
#print axioms logRel_fork
#print axioms logRel_allocN
#print axioms logRel_freeN
#print axioms logRel_load
#print axioms logRel_store
#print axioms negVar
#print axioms matchUnderBinder
#print axioms compareAfterLoad

end Simuliris.SimuLang.Test
