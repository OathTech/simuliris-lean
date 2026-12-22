/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/examples/program_transformations_in_weak_memory_models.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.NaInv.Inv
public import Simuliris.SimuLang.NaInv.ReadonlyRefl

/-! Eliminations and reorderings from Jaroslav Sevcik, *Program Transformations
in Weak Memory Models*, figures 4.6 and 4.7. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv.Examples.ProgramTransformationsInWeakMemoryModels
open SimpLang Iris Iris.BI NaLocsState GMap

section Eliminations
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaR_s]
def E_RaR_s : Expr := sl(let: r1 := !x in let: r2 := !x in (r1, r2))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaR_t]
def E_RaR_t : Expr := sl(let: r1 := !x in let: r2 := r1 in (r1, r2))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaW_s]
def E_RaW_s : Expr := sl(x <- r1 ;; let: r2 := !x in r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaW_t]
def E_RaW_t : Expr := sl(x <- r1 ;; let: r2 := r1 in r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_s]
def E_WaR_s : Expr := sl(let: r := !x in x <- r ;; r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_t]
def E_WaR_t : Expr := sl(let: r := !x in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WbW_s]
def E_WbW_s : Expr := sl(x <- r1 ;; x <- r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WbW_t]
def E_WbW_t : Expr := sl(x <- r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_IR_s]
def E_IR_s (v : Int) : Expr := sl(let: r := !x in let: r := #v in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_IR_t]
def E_IR_t (v : Int) : Expr := sl(let: r := #v in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_s1]
def E_WaR_s1 : Expr := sl(let: r := !ˢᶜ x in x <-ˢᶜ r ;; r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_t1]
def E_WaR_t1 : Expr := sl(let: r := !ˢᶜ x in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_s2]
def E_WaR_s2 : Expr := sl(let: r := !x in x <- r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_t2]
def E_WaR_t2 : Expr := sl(#())

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_s3]
def E_WaR_s3 : Expr := sl(let: r := !ˢᶜx in x <-ˢᶜ r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_t3]
def E_WaR_t3 : Expr := sl(#())

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WbW_s1]
def E_WbW_s1 : Expr := sl(x <-ˢᶜ r1 ;; x <-ˢᶜ r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WbW_t1]
def E_WbW_t1 : Expr := sl(x <-ˢᶜ r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_IR_s1]
def E_IR_s1 (v : Int) : Expr := sl(let: r := !ˢᶜ x in let: r := #v in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_IR_t1]
def E_IR_t1 (v : Int) : Expr := sl(let: r := #v in r)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaR_sim]
theorem E_RaR_sim : ⊢ log_rel E_RaR_t E_RaR_s := by
  log_rel
  iintro %xt %xs #Hx !> %π Hc
  sim_bind (.load _ _) (.load _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hx with ⟨%lₜ, %rfl, #Hl⟩
  to_sim
  iapply sim_bij_exploit_load π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
  iintro %q %vt %vs Hlt Hls #Hv Hc
  source_load
  target_load
  sim_val
  source_load
  sim_pures
  to_sim
  iapply sim_bij_release (naRead q) π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naRead q))
    lₛ lₜ vt vs (by simp) $$ Hl Hc Hlt Hls Hv
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  rw [genValRel.eq_def locRel (.pair _ _) (.pair _ _)]
  isplitr
  · iexact Hv
  iexact Hv

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_RaW_sim]
theorem E_RaW_sim : ⊢ log_rel E_RaW_t E_RaW_s := by
  log_rel
  iintro %xt %xs #Hx %rₜ %rₛ #Hr !> %π Hc
  sim_bind (.store _ _ _) (.store _ _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hx with ⟨%lₜ, %rfl, #Hl⟩
  to_sim
  iapply sim_bij_exploit_store π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, w, he, hw⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
  iintro %vt %vs Hlt Hls #Hv Hc
  source_store
  target_store
  sim_val
  source_load
  sim_pures
  to_sim
  iapply sim_bij_release naExcl π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naExcl))
    lₛ lₜ rₜ rₛ (by simp) $$ Hl Hc Hlt Hls Hr
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  iexact Hr

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WaR_sim]
theorem E_WaR_sim : ⊢ log_rel E_WaR_t E_WaR_s := by
  log_rel
  iintro %xt %xs #Hx !> %π Hc
  source_bind (.load _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hx with ⟨%lₜ, %rfl, #Hl⟩
  iterate 2 iapply sourceRed_base (Λ := simpLang)
  iterate 2 imodintro
  to_sim
  iapply sim_bij_exploit_store π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    safe_reach_bind (.load _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, s, n, he, hs⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    refine safe_reach_load P lₛ s σ _ _ n (by decide) hs (safe_reach_refl _ _ _ _ ?_)
    refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
    simpl_subst
    safe_reach_fill (.store _ _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, w, he, hw⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
  iintro %vt %vs Hlt Hls #Hv Hc
  source_load
  target_load
  source_store
  sim_pures
  to_sim
  iapply sim_bij_release naExcl π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naExcl))
    lₛ lₜ vt vs (by simp) $$ Hl Hc Hlt Hls Hv
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  iexact Hv

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_WbW_sim]
theorem E_WbW_sim : ⊢ log_rel E_WbW_t E_WbW_s := by
  log_rel
  iintro %rₜ %rₛ #Hr %xt %xs #Hx %uₜ %uₛ #Hu !> %π Hc
  sim_bind (.store _ _ _) (.store _ _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hx with ⟨%lₜ, %rfl, #Hl⟩
  to_sim
  iapply sim_bij_exploit_store π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, w, he, hw⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
  iintro %vt %vs Hlt Hls #Hv Hc
  source_store
  target_store
  sim_val
  source_store
  to_sim
  iapply sim_bij_release naExcl π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naExcl))
    lₛ lₜ rₜ rₛ (by simp) $$ Hl Hc Hlt Hls Hr
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.E_IR_sim]
theorem E_IR_sim (v : Int) : ⊢ log_rel (E_IR_t v) (E_IR_s v) := by
  log_rel
  iintro %xt %xs #Hx !> %π Hc
  sim_bind (.val _) (.load _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hx with ⟨%lₜ, %rfl, #Hl⟩
  to_sim
  iapply sim_bij_exploit_load π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
  iintro %q %vt %vs Hlt Hls #Hv Hc
  source_load
  sim_val
  sim_pures
  to_sim
  iapply sim_bij_release (naRead q) π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naRead q))
    lₛ lₜ vt vs (by simp) $$ Hl Hc Hlt Hls Hv
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  apply pure_intro
  rfl

end Eliminations

section Reorderings
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)
open BigSepL

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RR_s]
def R_RR_s (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     let: r1 := &(.load o₁ sl(x)) in let: r2 := &(.load o₂ sl(y)) in (r1, r2))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RR_t]
def R_RR_t (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     let: r2 := &(.load o₂ sl(y)) in let: r1 := &(.load o₁ sl(x)) in (r1, r2))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WW_s]
def R_WW_s (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     &(.store o₁ sl(x) sl(r1)) ;; &(.store o₂ sl(y) sl(r2)))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WW_t]
def R_WW_t (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     &(.store o₂ sl(y) sl(r2)) ;; &(.store o₁ sl(x) sl(r1)))

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WR_s]
def R_WR_s (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     &(.store o₁ sl(x) sl(r1)) ;; let: r2 := &(.load o₂ sl(y)) in r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WR_t]
def R_WR_t (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     let: r2 := &(.load o₂ sl(y)) in &(.store o₁ sl(x) sl(r1)) ;; r2)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RW_s]
def R_RW_s (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     let: r1 := &(.load o₁ sl(x)) in &(.store o₂ sl(y) sl(r2)) ;; r1)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RW_t]
def R_RW_t (o₁ o₂ : Order) (x y : Ident) : Expr :=
  sl(let: x := &(.globalVar x) in let: y := &(.globalVar y) in
     &(.store o₂ sl(y) sl(r2)) ;; let: r1 := &(.load o₁ sl(x)) in r1)

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RR_sim]
theorem R_RR_sim (o₁ o₂ : Order) (x y : Ident)
    (h₁ : o₁ ≠ .na2) (h₂ : o₂ ≠ .na2)
    (ho : o₁ = .na1 ∨ o₂ = .na1) :
    ⊢ log_rel (R_RR_t o₁ o₂ x y) (R_RR_s o₁ o₂ x y) := by
  log_rel
  iintro !> %π Hc
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel x _ π sim_bij_contains_globalbij
  iintro #Htx #Hsx #Hx
  sim_pures
  sim_pures
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel y _ π sim_bij_contains_globalbij
  iintro #Hty #Hsy #Hy
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global x _ $$ Htx
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global y _ $$ Hty
  sim_pures
  sim_pures
  to_sim
  rcases ho with rfl | rfl
  · iapply sim_bij_exploit_load π (globalLoc x) (globalLoc x) _ _ _ ∅ ?_ (by simp) $$ Hx Hc
    · intro P σ
      safe_reach_fill (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_loadNa1 σ _ P) ?_
      rintro ⟨l, v, n, he, hv⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
    iintro %q %vt %vs Ht Hs #Hv Hc
    source_load
    sim_pures
    sim_bind (.load _ _) (.load _ _)
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc x) (globalLoc x, naRead q)
    let cells := [((((globalLoc x, globalLoc x), vt), vs), q)]
    iapply sim_bij_load_pointstolist cells π (globalLoc y) (globalLoc y) _
      c o₂ h₂ ?_ $$ Hy Hc [Ht Hs]
    · intro l t st hl
      by_cases he : l = globalLoc x
      · subst l
        simp only [c, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨0, vt, vs, rfl⟩
      · simp [c, lookup_insert_ne he] at hl
    · unfold cells pointstoList
      iapply bigSepL_singleton.mpr
      dsimp only
      iframe Ht Hs Hv Hx
    iintro %wt %ws #Hw Hc Hms
    unfold pointstoList cells
    icases bigSepL_singleton.mp $$ Hms with ⟨Ht, Hs, -, -⟩
    sim_val
    target_load
    sim_pures
    to_sim
    iapply sim_bij_release (naRead q) π _ _ _ c
      (globalLoc x) (globalLoc x) vt vs (by unfold c; simp) $$ Hx Hc Ht Hs Hv
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    rw [genValRel.eq_def locRel (.pair _ _) (.pair _ _)]
    isplitr
    · iexact Hv
    iexact Hw
  · iapply sim_bij_exploit_load π (globalLoc y) (globalLoc y) _ _ _ ∅ ?_ (by simp) $$ Hy Hc
    · intro P σ
      safe_reach_bind (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := @safe_implies_loadScNa1 o₁ σ _ P ⟨h₁⟩) ?_
      rintro ⟨l, s, n, he, hs⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      refine safe_reach_load P (globalLoc x) s σ _ _ n h₁ hs (safe_reach_refl _ _ _ _ ?_)
      refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
      simpl_subst
      safe_reach_fill (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_loadNa1 σ _ P) ?_
      rintro ⟨l, v, n, he, hv⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
    iintro %q %vt %vs Ht Hs #Hv Hc
    target_load
    sim_pures
    sim_bind (.load _ _) (.load _ _)
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc y) (globalLoc y, naRead q)
    let cells := [((((globalLoc y, globalLoc y), vt), vs), q)]
    iapply sim_bij_load_pointstolist cells π (globalLoc x) (globalLoc x) _
      c o₁ h₁ ?_ $$ Hx Hc [Ht Hs]
    · intro l t st hl
      by_cases he : l = globalLoc y
      · subst l
        simp only [c, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨0, vt, vs, rfl⟩
      · simp [c, lookup_insert_ne he] at hl
    · unfold cells pointstoList
      iapply bigSepL_singleton.mpr
      dsimp only
      iframe Ht Hs Hv Hy
    iintro %wt %ws #Hw Hc Hms
    unfold pointstoList cells
    icases bigSepL_singleton.mp $$ Hms with ⟨Ht, Hs, -, -⟩
    sim_val
    source_load
    sim_pures
    to_sim
    iapply sim_bij_release (naRead q) π _ _ _ c
      (globalLoc y) (globalLoc y) vt vs (by unfold c; simp) $$ Hy Hc Ht Hs Hv
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    rw [genValRel.eq_def locRel (.pair _ _) (.pair _ _)]
    isplitr
    · iexact Hw
    iexact Hv

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WW_sim]
theorem R_WW_sim (o₁ o₂ : Order) (x y : Ident)
    (hne : x ≠ y) (h₁ : o₁ ≠ .na2) (h₂ : o₂ ≠ .na2)
    (ho : o₂ = .na1) :
    ⊢ log_rel (R_WW_t o₁ o₂ x y) (R_WW_s o₁ o₂ x y) := by
  log_rel
  iintro %st %ss #Hsval %rt %rs #Hr !> %π Hc
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel x _ π sim_bij_contains_globalbij
  iintro #Htx #Hsx #Hx
  sim_pures
  sim_pures
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel y _ π sim_bij_contains_globalbij
  iintro #Hty #Hsy #Hy
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global x _ $$ Htx
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global y _ $$ Hty
  sim_pures
  sim_pures
  to_sim
  have hxy : globalLoc x ≠ globalLoc y := fun h => hne (globalLoc_inj h)
  subst o₂
  cases o₁ with
  | na2 => contradiction
  | sc =>
    iapply sim_bij_exploit_store π (globalLoc y) (globalLoc y) _ _ _ ∅ ?_ (by simp) $$ Hy Hc
    · intro P σ
      safe_reach_bind (.store _ _ _)
      refine safe_reach_store P (globalLoc x) rs σ .sc _ (by decide) (safe_reach_refl _ _ _ _ ?_)
      refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
      simp only [subst'_anon, id_eq]
      refine safe_reach_safe_implies (Λ := simpLang) _ _ _ P _
        (hi := safe_implies_storeNa1 _ _ P _) ?_
      rintro ⟨l, w, he, hw⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      simp only [stateUpdHeap, lookup_insert_ne hxy.symm] at hw
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨ss, rfl, w, hw⟩)
    iintro %vt %vs Ht Hs #Hv Hc
    target_store
    sim_pures
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc y)
      (globalLoc y, naExcl)
    rw [show sl(#(globalLoc x) <-ˢᶜ &(.val rt)) =
          fill [] sl(#(globalLoc x) <-ˢᶜ &(.val rt)) from rfl,
        show Seq(sl(#(globalLoc x) <-ˢᶜ &(.val rs)), .store .na1 sl(#(globalLoc y)) (.val ss)) =
          fill [SeqEctx(.store .na1 sl(#(globalLoc y)) (.val ss))] sl(#(globalLoc x) <-ˢᶜ &(.val rs)) from rfl]
    iapply sim_bij_store_sc []
      [SeqEctx(.store .na1 sl(#(globalLoc y)) (.val ss))]
      π (globalLoc x) (globalLoc x) rt rs _ c
      (by unfold c; rw [lookup_insert_ne hxy]; rfl) ?_ $$ Hx Hc Hr
    · intro l t st P σ hl
      by_cases he : l = globalLoc y
      · subst l
        simp only [c, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [fill, List.foldl, flip, fillItem]
        refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
        simp only [subst'_anon, id_eq]
        exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨ss, rfl⟩)
      · simp [c, lookup_insert_ne he] at hl
    iintro Hc
    simp only [fill, List.foldl, flip, fillItem]
    source_store
    to_sim
    iapply sim_bij_release naExcl π _ _ _ c
      (globalLoc y) (globalLoc y) st ss (by unfold c; simp) $$ Hy Hc Ht Hs Hsval
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    apply pure_intro
    rfl
  | na1 =>
    iapply sim_bij_exploit_store π (globalLoc x) (globalLoc x) _ _ _ ∅ ?_ (by simp) $$ Hx Hc
    · intro P σ
      safe_reach_fill (.store _ _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_storeNa1 σ _ P _) ?_
      rintro ⟨l, w, he, hw⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
    iintro %vt %vs Ht Hs #Hv Hc
    source_store
    sim_pures
    sim_bind (.store _ _ _) (.store _ _ _)
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc x) (globalLoc x, naExcl)
    iapply sim_bij_store_na π (globalLoc y) (globalLoc y) st ss _ c
      (by unfold c; rw [lookup_insert_ne hxy.symm]; rfl) $$ Hy Hc Hsval
    iintro Hc
    sim_val
    target_store
    to_sim
    iapply sim_bij_release naExcl π _ _ _ c
      (globalLoc x) (globalLoc x) rt rs (by unfold c; simp) $$ Hx Hc Ht Hs Hr
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    apply pure_intro
    rfl

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_WR_sim]
theorem R_WR_sim (o₁ o₂ : Order) (x y : Ident)
    (hne : x ≠ y) (h₁ : o₁ ≠ .na2) (h₂ : o₂ ≠ .na2)
    (ho : o₁ = .na1 ∨ o₂ = .na1) :
    ⊢ log_rel (R_WR_t o₁ o₂ x y) (R_WR_s o₁ o₂ x y) := by
  log_rel
  iintro %rt %rs #Hr !> %π Hc
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel x _ π sim_bij_contains_globalbij
  iintro #Htx #Hsx #Hx
  sim_pures
  sim_pures
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel y _ π sim_bij_contains_globalbij
  iintro #Hty #Hsy #Hy
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global x _ $$ Htx
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global y _ $$ Hty
  sim_pures
  sim_pures
  to_sim
  have hxy : globalLoc x ≠ globalLoc y := fun h => hne (globalLoc_inj h)
  cases o₁ with
  | na2 => contradiction
  | sc =>
    have ho₂ := ho.resolve_left (by decide)
    subst o₂
    iapply sim_bij_exploit_load π (globalLoc y) (globalLoc y) _ _ _ ∅ ?_ (by simp) $$ Hy Hc
    · intro P σ
      safe_reach_bind (.store _ _ _)
      refine safe_reach_store P (globalLoc x) rs σ .sc _ (by decide) (safe_reach_refl _ _ _ _ ?_)
      refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
      simp only [subst'_anon, id_eq]
      safe_reach_fill (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ _ _ P _
        (hi := safe_implies_loadNa1 _ _ P) ?_
      rintro ⟨l, w, n, he, hw⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      simp only [stateUpdHeap, lookup_insert_ne hxy.symm] at hw
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, w, hw⟩)
    iintro %q %vt %vs Ht Hs #Hv Hc
    target_load
    sim_pures
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc y)
      (globalLoc y, naRead q)
    rw [show Seq(sl(#(globalLoc x) <-ˢᶜ &(.val rt)), .val vt) =
          fill [SeqEctx(.val vt)] sl(#(globalLoc x) <-ˢᶜ &(.val rt)) from rfl,
        show Seq(sl(#(globalLoc x) <-ˢᶜ &(.val rs)), sl(let: r2 := !#(globalLoc y) in r2)) =
          fill [SeqEctx(sl(let: r2 := !#(globalLoc y) in r2))] sl(#(globalLoc x) <-ˢᶜ &(.val rs)) from rfl]
    iapply sim_bij_store_sc [SeqEctx(.val vt)]
      [SeqEctx(sl(let: r2 := !#(globalLoc y) in r2))]
      π (globalLoc x) (globalLoc x) rt rs _ c
      (by unfold c; rw [lookup_insert_ne hxy]; rfl) ?_ $$ Hx Hc Hr
    · intro l t st P σ hl
      by_cases he : l = globalLoc y
      · subst l
        simp only [c, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [fill, List.foldl, flip, fillItem]
        refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
        simp only [subst'_anon, id_eq]
        safe_reach_fill (.load _ _)
        exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨sv(#()), rfl⟩)
      · simp [c, lookup_insert_ne he] at hl
    iintro Hc
    simp only [fill, List.foldl, flip, fillItem]
    source_load
    sim_pures
    to_sim
    iapply sim_bij_release (naRead q) π _ _ _ c
      (globalLoc y) (globalLoc y) vt vs (by unfold c; simp) $$ Hy Hc Ht Hs Hv
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    iexact Hv
  | na1 =>
    iapply sim_bij_exploit_store π (globalLoc x) (globalLoc x) _ _ _ ∅ ?_ (by simp) $$ Hx Hc
    · intro P σ
      safe_reach_fill (.store _ _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_storeNa1 σ _ P _) ?_
      rintro ⟨l, w, he, hw⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
    iintro %vt %vs Ht Hs #Hv Hc
    source_store
    sim_pures
    sim_bind (.load _ _) (.load _ _)
    to_sim
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc x) (globalLoc x, naExcl)
    iapply sim_bij_load π (globalLoc y) (globalLoc y) _ c o₂
      (by unfold c; rw [lookup_insert_ne hxy.symm]; rfl) h₂ $$ Hy Hc
    iintro %wt %ws Hw Hc
    sim_val
    target_store
    sim_pures
    to_sim
    iapply sim_bij_release naExcl π _ _ _ c
      (globalLoc x) (globalLoc x) rt rs (by unfold c; simp) $$ Hx Hc Ht Hs Hr
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    iexact Hw

@[rocq_alias simuliris.simulang.na_inv.examples.program_transformations_in_weak_memory_models.R_RW_sim]
theorem R_RW_sim (o₁ o₂ : Order) (x y : Ident)
    (hne : x ≠ y) (h₁ : o₁ ≠ .na2) (h₂ : o₂ ≠ .na2)
    (ho : o₂ = .na1) :
    ⊢ log_rel (R_RW_t o₁ o₂ x y) (R_RW_s o₁ o₂ x y) := by
  log_rel
  iintro %rt %rs #Hr !> %π Hc
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel x _ π sim_bij_contains_globalbij
  iintro #Htx #Hsx #Hx
  sim_pures
  sim_pures
  source_bind (.globalVar _)
  iapply sourceRed_global' locRel y _ π sim_bij_contains_globalbij
  iintro #Hty #Hsy #Hy
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global x _ $$ Htx
  sim_pures
  sim_pures
  target_bind (.globalVar _)
  iapply targetRed_global y _ $$ Hty
  sim_pures
  sim_pures
  to_sim
  have hxy : globalLoc x ≠ globalLoc y := fun h => hne (globalLoc_inj h)
  subst o₂
  iapply sim_bij_exploit_store π (globalLoc y) (globalLoc y) _ _ _ ∅ ?_ (by simp) $$ Hy Hc
  · intro P σ
    safe_reach_bind (.load _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := @safe_implies_loadScNa1 o₁ σ _ P ⟨h₁⟩) ?_
    rintro ⟨l, s, n, he, hs⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    refine safe_reach_load P (globalLoc x) s σ _ _ n h₁ hs (safe_reach_refl _ _ _ _ ?_)
    refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.let_ _ _ _ _ _ rfl) ?_
    simpl_subst
    safe_reach_fill (.store _ _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, w, he, hw⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl, w, hw⟩)
  iintro %vt %vs Ht Hs #Hv Hc
  target_store
  sim_pures
  sim_bind (.load _ _) (.load _ _)
  to_sim
  let c := (∅ : GMap Loc (Loc × NaLocsState)).insert (globalLoc y) (globalLoc y, naExcl)
  iapply sim_bij_load π (globalLoc x) (globalLoc x) _ c o₁
    (by unfold c; rw [lookup_insert_ne hxy]; rfl) h₁ $$ Hx Hc
  iintro %wt %ws Hw Hc
  sim_val
  source_store
  sim_pures
  to_sim
  iapply sim_bij_release naExcl π _ _ _ c
    (globalLoc y) (globalLoc y) rt rs (by unfold c; simp) $$ Hy Hc Ht Hs Hr
  unfold c
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  iexact Hw

end Reorderings
end Simuliris.SimuLang.NaInv.Examples.ProgramTransformationsInWeakMemoryModels
