module

public import Simuliris.SimuLang.Behavior

namespace Simuliris.SimuLang.Test
open SimpLang Iris.Std

-- Each application of CtxRef needs its own closure proof. The two
-- intermediate functions then have the same name, binder, body and table.
public theorem composeInCaller (e₁ e₂ e₃ : Expr) (h₁₂ : CtxRef e₁ e₂) (h₂₃ : CtxRef e₂ e₃)
    (C : Ctx) (f x : Ident) (p : SimpLang.Prog)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p)
    (hc : CtxWf C) (hends : freeVars (fillCtx C e₁) ∪ freeVars (fillCtx C e₃) ⊆ {x})
    (hmiddle : freeVars (fillCtx C e₂) ⊆ {x}) :
    ProgRef (p.insert f (x, fillCtx C e₁)) (p.insert f (x, fillCtx C e₃)) := by
  refine prog_ref_trans _ (p.insert f (x, fillCtx C e₂)) _ (h₁₂ C f x p hp hc ?_)
    (h₂₃ C f x p hp hc ?_)
  · intro y hy
    rcases LawfulSet.mem_union.mp hy with h | h
    · exact hends y (LawfulSet.mem_union.mpr (.inl h))
    · exact hmiddle y h
  · intro y hy
    rcases LawfulSet.mem_union.mp hy with h | h
    · exact hmiddle y h
    · exact hends y (LawfulSet.mem_union.mpr (.inr h))

-- Closed endpoints alone supply no information about the middle term.
example (x y : Ident) (hne : y ≠ x) :
    (freeVars (fillCtx [] sl(#1)) ∪ freeVars (fillCtx [] sl(#2)) ⊆ {x}) ∧
    ¬ (freeVars (fillCtx [] (.var y)) ⊆ {x}) := by
  constructor
  · intro z hz
    simp [fillCtx, freeVars, LawfulSet.mem_empty] at hz
  · intro h
    exact hne (LawfulSet.mem_singleton.mp (h y (LawfulSet.mem_singleton.mpr rfl)))

example (t s : Loc) : ObsVal sv((#t, SOMEV #1)) sv((#s, SOMEV #1)) := ⟨trivial, rfl⟩
example (t : Loc) : ¬ ObsVal sv(#t) sv(#()) := by simp [ObsVal]
example (e : Expr) : ¬ ExprWf (.load .na2 e) := fun h => h.1 rfl
example (e v : Expr) : ¬ ExprWf (.store .na2 e v) := fun h => h.1 rfl

#print axioms obsVal_refl
#print axioms obsVal_trans
#print axioms prog_ref_refl
#print axioms prog_ref_trans
#print axioms ctx_ref_refl
#print axioms composeInCaller

end Simuliris.SimuLang.Test
