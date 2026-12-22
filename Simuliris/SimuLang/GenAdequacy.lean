/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/gen_adequacy.v at 669e5f6.
-/
module

public import Simuliris.Logic.Satisfiable
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.ClosedSim
public import Simuliris.Simulation.Adequacy
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.GenValRel
public import Simuliris.SimuLang.Wf

/-! Adequacy of logical relations over the SimuLang heap. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang GMap Iris Iris.BI BigSepM
local stepindex Nat
local bi (IProp GF)

section Adequacy
variable {GF : BundledGFunctors}

@[rocq_alias simuliris.simulang.gen_adequacy.gen_val_rel_obs]
theorem genValRel_obs (R : Loc → Loc → IProp GF) (vₜ vₛ : Val) :
    genValRel R vₜ vₛ ⊢ ⌜ObsVal vₜ vₛ⌝ := by
  induction vₜ generalizing vₛ with
  | lit l =>
    cases vₛ with
    | lit r =>
      cases l <;> cases r <;> first | exact .rfl | exact pure_intro trivial
    | _ => cases l <;> exact false_elim
  | pair v w ihv ihw =>
    cases vₛ with
    | pair t u =>
      rw [genValRel.eq_def]
      dsimp only
      iintro ⟨Hv, Hw⟩
      ihave %hv := ihv t $$ Hv
      ihave %hw := ihw u $$ Hw
      ipureintro
      exact ⟨hv, hw⟩
    | _ => exact false_elim
  | injL v ih | injR v ih =>
    cases vₛ <;> first | exact false_elim | exact ih _

@[rocq_alias simuliris.simulang.gen_adequacy.simplang_adequacy]
theorem simpLang_adequacy [SHeapGpreS GF] (pₜ pₛ : SimpLang.Prog)
    (hrel : isat (M := IResUR GF) iprop(∀ (_gs : SHeapGS GF) (gs : GMap Ident Val),
      ⌜GMap.Forall (fun _ v => ValWf v) gs⌝ -∗
      |==> ∃ (_i : SHeapInv GF) (R : Loc → Loc → IProp GF),
        ([∗map] f ↦ fn ∈ pₜ, f @ₜ fn) -∗
        ([∗map] f ↦ fn ∈ pₛ, f @ₛ fn) -∗
        ([∗map] n ↦ v ∈ gs, globalLoc n ↦t v ∗ targetBlockSize (globalLoc n) (some 1) ∗
          globalLoc n ↦s v ∗ sourceBlockSize (globalLoc n) (some 1)) -∗
        targetGlobals (dom gs) -∗ sourceGlobals (dom gs) ==∗
        sheapInv pₛ (stateInit gs) [.call sl(f#(Ident.ofString "main")) sl(#())] ∗
        extRel (Λ := simpLang) 0 sv(#()) sv(#()) ∗
        (∀ vₜ vₛ, extRel (Λ := simpLang) 0 vₜ vₛ -∗ genValRel R vₜ vₛ) ∗
        progRel (Λ := simpLang) pₜ pₛ)) :
    ProgRef pₜ pₛ := by
  apply slsls_adequacy (PROP := IProp GF) (Λ := simpLang) (sat := isat)
    InitState (Ident.ofString "main") sv(#()) ObsVal
  refine sat_mono _ _ ?_ hrel
  iintro Hrel %σₜ %σₛ %hi
  obtain ⟨gs, hw, rfl, rfl⟩ := hi
  imod sheap_init pₜ gs pₛ gs [.call sl(f#(Ident.ofString "main")) sl(#())] with ⟨%g, Hinit⟩
  imod Hrel $$ %g %gs %hw with ⟨%i, %R, Hrel⟩
  icases Hinit $$ %i with ⟨Hstate, Hpt, Hmt, Hps, Hms, Hgs, Hgt, Hprogs⟩
  imod Hrel $$ Hpt Hps [Hmt Hms] Hgt Hgs with ⟨Hinv, Hunit, Hobs, Hrel⟩
  · simp only [bigSepM_sep_eq]
    icases Hmt with ⟨Ht, Hbt⟩
    icases Hms with ⟨Hs, Hbs⟩
    iframe Ht Hbt Hs Hbs
  imodintro
  iexists (sheapGS_simulirisGS (GF := GF))
  iframe Hrel Hprogs Hunit
  isplitl [Hstate Hinv]
  · rw [show Simuliris.ofCall (Λ := simpLang) (Ident.ofString "main") sv(#()) =
        Expr.call sl(f#(Ident.ofString "main")) sl(#()) from rfl]
    iapply Hstate $$ Hinv
  iintro %vₛ %vₜ Hext
  iapply genValRel_obs R
  iapply Hobs $$ Hext

end Adequacy
end Simuliris.SimuLang
