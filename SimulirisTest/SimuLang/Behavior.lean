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

-- Use a real call to main in the empty context. A value body leaves the state
-- unchanged, starts no other threads and cannot take a second step.
private abbrev mainName := Ident.ofString "main"
private abbrev entry := SimpLang.ofCall mainName sv(#())
private abbrev constantProg (v : Val) := (∅ : SimpLang.Prog).insert mainName ([], Expr.val v)

private theorem constantStep (v : Val) (σ : State) :
    PoolStep (Λ := simpLang) (constantProg v) [entry] σ 0 [.val v] σ := by
  refine (pool_step_singleton ..).mpr ⟨.val v, [], ?_, rfl, rfl⟩
  exact base_prim_step (Λ := simpLang) _ _ _ _ _ _ (call_base_step_intro (Λ := simpLang)
    (constantProg v) mainName sv(#()) ([], .val v) σ (by simp [constantProg]))

private theorem constantOutcomes (v : Val) (σ : State) (T σ' I)
    (hs : PoolSteps (Λ := simpLang) (constantProg v) [entry] σ I T σ') :
    NotStuckPool (Λ := simpLang) (constantProg v) T σ' ∧
    ((I = [] ∧ T = [entry]) ∨ (I = [0] ∧ T = [.val v])) := by
  cases hs with
  | refl =>
    refine ⟨?_, .inl ⟨rfl, rfl⟩⟩
    intro e i hi
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hi)
    obtain ⟨e', efs, h, _, _⟩ := (pool_step_singleton ..).mp (constantStep v σ)
    exact .inr ⟨e', _, efs, h⟩
  | step _ _ _ _ σ₁ _ _ _ hs hrest =>
    obtain ⟨e', efs, h, rfl, rfl⟩ := (pool_step_singleton ..).mp hs
    obtain ⟨fn, hl, he, rfl, rfl⟩ := prim_step_call_inv (Λ := simpLang) (constantProg v)
      [] mainName sv(#()) e' σ σ₁ efs h
    simp [constantProg] at hl
    subst fn
    change e' = .val v at he
    subst e'
    obtain ⟨ht, _, hi⟩ := pool_steps_values _ _ _ _ _ _ hrest (by simp; rfl)
    exact ⟨val_safe (Λ := simpLang) _ v _ _ _ _ hrest, .inr ⟨by rw [hi], ht⟩⟩

private theorem constantSafe (v : Val) (σ : State) :
    Safe (Λ := simpLang) (constantProg v) entry σ :=
  fun T s I h => (constantOutcomes v σ T s I h).1

private theorem emptyInit : InitState (stateInit ∅) (stateInit ∅) :=
  ⟨∅, by simp [GMap.Forall], rfl, rfl⟩

private theorem observeReturn (t s : Val) (h : CtxRef (.val t) (.val s)) : ObsVal t s := by
  have hp : ProgRef (constantProg t) (constantProg s) :=
    h [] mainName [] ∅ (by simp [GMap.Forall]) (by simp [CtxWf, GenCtxWf])
      (by intro z hz; simp [fillCtx, freeVars, LawfulSet.mem_empty] at hz)
  let σ := stateInit ∅
  obtain ⟨w, T, σ', J, hw, hobs⟩ := (hp σ σ emptyInit (constantSafe s σ)).2.1 t [] σ [0]
    ((pool_steps_single ..).mp (constantStep t σ))
  rcases (constantOutcomes s σ _ _ _ hw).2 with ⟨_, he⟩ | ⟨_, he⟩
  · change Expr.val w :: T = [.call _ _] at he
    cases he
  · change Expr.val w :: T = [.val s] at he
    cases he
    exact hobs

-- The safety premise has a witness, so different integer results refute refinement.
public theorem distinctReturns : ¬ CtxRef sl(#0) sl(#1) := by
  intro h
  have hv := observeReturn sv(#0) sv(#1) h
  simp [ObsVal] at hv

private theorem missingMainUnsafe (σ : State) :
    ¬ Safe (Λ := simpLang) ∅ entry σ := by
  intro h
  obtain ⟨fn, hl⟩ := safe_call_in_prg (Λ := simpLang) ∅ [] entry σ σ mainName sv(#()) h (.refl _ _)
  simp at hl

-- A missing main makes the source safety premise impossible. In the other
-- direction the constant source is safe, so deleting main fails refinement.
public theorem safetyDirection (v : Val) :
    let p := (∅ : SimpLang.Prog).insert (Ident.ofString "main") ([], .val v)
    ProgRef p ∅ ∧ ¬ ProgRef ∅ p := by
  refine ⟨fun _ s _ h => (missingMainUnsafe s h).elim, ?_⟩
  intro h
  exact missingMainUnsafe _ (h _ _ emptyInit (constantSafe v _)).2.2

-- A recursive main with one thread steps forever and schedules the only
-- enabled thread at every step.
private abbrev loopProg := (∅ : SimpLang.Prog).insert mainName ([], entry)

private theorem loopDiverges (σ : State) : FairDiv (Λ := simpLang) loopProg [entry] σ := by
  have step : PoolStep (Λ := simpLang) loopProg [entry] σ 0 [entry] σ := by
    refine (pool_step_singleton ..).mpr ⟨entry, [], ?_, rfl, rfl⟩
    exact base_prim_step (Λ := simpLang) _ _ _ _ _ _ (call_base_step_intro (Λ := simpLang)
      loopProg mainName sv(#()) ([], entry) σ (by simp [loopProg]))
  let f : DivExec (Λ := simpLang) loopProg [entry] σ :=
    ⟨fun _ => (([entry], σ), 0), rfl, rfl, fun _ => step⟩
  refine ⟨f, ?_⟩
  rintro i ⟨m, hm⟩ k
  obtain ⟨e, h, _⟩ := hm m (Nat.le_refl _)
  change [entry][i]? = some e at h
  cases i with
  | zero => exact ⟨k, Nat.le_refl k, rfl⟩
  | succ => simp at h

-- Two steps already contradict the complete traces of the constant source.
public theorem rejectDivergence (v : Val) :
    let main := Ident.ofString "main"
    ¬ ProgRef ((∅ : SimpLang.Prog).insert main ([], SimpLang.ofCall main sv(#())))
      ((∅ : SimpLang.Prog).insert main ([], .val v)) := by
  intro _ h
  obtain ⟨f, _⟩ := (h _ _ emptyInit (constantSafe v _)).1 (loopDiverges _)
  have hlen : (divExecTrace f 2).length = 2 := by simp [divExecTrace]
  rcases (constantOutcomes v _ _ _ _ (divExec_steps f 2)).2 with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
    simp [hi] at hlen

#print axioms obsVal_refl
#print axioms obsVal_trans
#print axioms prog_ref_refl
#print axioms prog_ref_trans
#print axioms ctx_ref_refl
#print axioms composeInCaller
#print axioms distinctReturns
#print axioms safetyDirection
#print axioms rejectDivergence

end Simuliris.SimuLang.Test
