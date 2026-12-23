/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/inv.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimHeap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.Heapbij
public import Simuliris.SimuLang.GenValRel
public import Simuliris.SimuLang.Globalbij
public import Simuliris.SimuLang.Proofmode
public meta import Lean.Elab.Tactic

/-! The simple invariant relates two heaps using full shares in a block bijection. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv
open SimpLang GMap Iris Iris.BI BigSepL2
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.inv.simpleGS]
class SimpleGS (GF : BundledGFunctors) where
  simpleGS_heapGS : SHeapGS GF
  simpleGS_bijGS : HeapBijGS GF

attribute [rocq_alias simuliris.simulang.simple_inv.inv.SimpleGS] SimpleGS.mk
attribute [rocq_alias simuliris.simulang.simple_inv.inv.simpleGS_heapGS] SimpleGS.simpleGS_heapGS
attribute [rocq_alias simuliris.simulang.simple_inv.inv.simpleGS_bijGS] SimpleGS.simpleGS_bijGS
attribute [reducible, instance] SimpleGS.simpleGS_heapGS SimpleGS.simpleGS_bijGS

scoped notation "val_rel" => genValRel locRel
scoped notation "log_rel" => genLogRel (Λ := simpLang) val_rel (fun _ => iprop(True))

section FixHeap
variable {GF : BundledGFunctors} [SimpleGS GF]
local notation "simE" => simExpr (Λ := simpLang)

@[rocq_alias simuliris.simulang.simple_inv.inv.simple_inv]
instance simpleInv : SHeapInv GF where
  sheapInv _ _ _ := iprop(∃ L, heapbijInterp L (fun _ _ q => q = some 1) ∗ globalbijInterp locRel)
  sheapInv_pure_prim_step _ _ _ _ _ _ _ _ := .rfl
  sheapExtRel _ := val_rel

@[rocq_alias simuliris.simulang.simple_inv.inv.sheapInvStateIndependent_instance_0]
instance simpleInv_stateIndependent : SHeapInvStateIndependent (GF := GF) where
  sheapInv_state_independent _ _ _ _ _ _ := .rfl

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_contains_globalbij]
theorem sim_bij_contains_globalbij : SHeapInvContainsGlobalbij (GF := GF) locRel := by
  intro _ _ _
  dsimp only [sheapInv, simpleInv]
  iintro ⟨%_, _, H⟩
  iexact H

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_load_sc]
theorem sim_bij_load_sc (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load .sc (.val (.lit (.loc lₜ)))) (.load .sc (.val (.lit (.loc lₛ)))) := by
  iintro #Hbij Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, m, he, hl⟩ := pool_safe_implies (hi := safe_implies_loadSc σs _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read m) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .read m at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iexists (Expr.val v), ([] : List Expr), σs
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  isplitl [Hsim]
  · iapply Hsim $$ %w %v Hv
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_load_na2]
theorem sim_bij_load_na2 (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load .na2 (.val (.lit (.loc lₜ)))) (.load .na2 (.val (.lit (.loc lₛ)))) := by
  iintro #Hbij Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, m, he, hl⟩ := pool_safe_implies (hi := safe_implies_loadNa2 σs _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read (m + 1)) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .read (m + 1) at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  obtain ⟨hn, hv⟩ := hw
  cases hn.symm
  cases hv.symm
  imod allocRel_write bₜ bₛ σs σt o v (.read (m + 1)) (.read m) v w
    (fun _ _ q => q = some 1) hl (fun _ h => h) $$ Halloc Hs Ht Hv with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists (Expr.val v), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.read m, v)) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  isplitl [Hsim]
  · iapply Hsim $$ %w %v Hv
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_load_na1]
theorem sim_bij_load_na1 (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load .na1 (.val (.lit (.loc lₜ)))) (.load .na1 (.val (.lit (.loc lₛ)))) := by
  iintro #Hbij Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, m, he, hl⟩ := pool_safe_implies (hi := safe_implies_loadNa1 σs _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read m) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .read m at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  obtain ⟨hn, hv⟩ := hw
  cases hn.symm
  cases hv.symm
  imod allocRel_write bₜ bₛ σs σt o v (.read m) (.read (m + 1)) v w
    (fun _ _ q => q = some 1) hl (fun _ h => h) $$ Halloc Hs Ht Hv with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists (Expr.load .na2 (.val (.lit (.loc ⟨bₛ, o⟩)))), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.read (m + 1), v)) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  isplitl [Hsim]
  · iapply sim_bij_load_na2 $$ [] Hsim
    rw [locRel]
    iframe Hbij
    ipureintro
    rfl
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_load]
theorem sim_bij_load (π : ThreadId) (lₜ lₛ : Loc) (o : Order) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load o (.val (.lit (.loc lₜ)))) (.load o (.val (.lit (.loc lₛ)))) := by
  cases o
  · exact sim_bij_load_sc π lₜ lₛ Φ
  · exact sim_bij_load_na1 π lₜ lₛ Φ
  · exact sim_bij_load_na2 π lₜ lₛ Φ

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_store_sc]
theorem sim_bij_store_sc (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      val_rel vₜ vₛ -∗ simE Φ π sl(#()) sl(#()) -∗
      simE Φ π (.store .sc (.val (.lit (.loc lₜ))) (.val vₜ))
        (.store .sc (.val (.lit (.loc lₛ))) (.val vₛ)) := by
  iintro #Hbij Hval Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, he, hl⟩ := pool_safe_implies (hi := safe_implies_storeSc σs _ Ps _) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read 0) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .read 0 at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imod allocRel_write bₜ bₛ σs σt o v (.read 0) (.read 0) vₛ vₜ
    (fun _ _ q => q = some 1) hl (fun _ h => h) $$ Halloc Hs Ht Hval with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists sl(#()), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.read 0, vₛ)) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  iframe Hsim
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_store_na2]
theorem sim_bij_store_na2 (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      val_rel vₜ vₛ -∗ simE Φ π sl(#()) sl(#()) -∗
      simE Φ π (.store .na2 (.val (.lit (.loc lₜ))) (.val vₜ))
        (.store .na2 (.val (.lit (.loc lₛ))) (.val vₛ)) := by
  iintro #Hbij Hval Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, he, hl⟩ := pool_safe_implies (hi := safe_implies_storeNa2 σs _ Ps _) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.write) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .write at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imod allocRel_write bₜ bₛ σs σt o v (.write) (.read 0) vₛ vₜ
    (fun _ _ q => q = some 1) hl (fun _ h => h) $$ Halloc Hs Ht Hval with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists sl(#()), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.read 0, vₛ)) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  iframe Hsim
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_store_na1]
theorem sim_bij_store_na1 (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗
      val_rel vₜ vₛ -∗ simE Φ π sl(#()) sl(#()) -∗
      simE Φ π (.store .na1 (.val (.lit (.loc lₜ))) (.val vₜ))
        (.store .na1 (.val (.lit (.loc lₛ))) (.val vₛ)) := by
  iintro #Hbij Hval Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, he, hl⟩ := pool_safe_implies (hi := safe_implies_storeNa1 σs _ Ps _) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read 0) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hw, %he, #Hv⟩
  change st = .read 0 at he
  subst st
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imod allocRel_write bₜ bₛ σs σt o v (.read 0) (.write) v w
    (fun _ _ q => q = some 1) hl (fun _ h => h) $$ Halloc Hs Ht Hv with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists (Expr.store .na2 (.val (.lit (.loc ⟨bₛ, o⟩))) (.val vₛ)), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.write, v)) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  isplitl [Hsim Hval]
  · iapply sim_bij_store_na2 $$ [] Hval Hsim
    rw [locRel]
    iframe Hbij
    ipureintro
    rfl
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_store]
theorem sim_bij_store (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (o : Order)
    (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗ val_rel vₜ vₛ -∗ simE Φ π sl(#()) sl(#()) -∗
      simE Φ π (.store o (.val (.lit (.loc lₜ))) (.val vₜ))
        (.store o (.val (.lit (.loc lₛ))) (.val vₛ)) := by
  cases o
  · exact sim_bij_store_sc π lₜ lₛ vₜ vₛ Φ
  · exact sim_bij_store_na1 π lₜ lₛ vₜ vₛ Φ
  · exact sim_bij_store_na2 π lₜ lₛ vₜ vₛ Φ

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_free]
theorem sim_bij_free (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF) (n : Int) :
    ⊢ lₜ ↔h lₛ -∗ simE Φ π sl(#()) sl(#()) -∗
      simE Φ π (.freeN (.val (.lit (.int n))) (.val (.lit (.loc lₜ))))
        (.freeN (.val (.lit (.int n))) (.val (.lit (.loc lₛ)))) := by
  iintro #Hbij Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, ⟨%L, Hinv, #Hgs⟩⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, m, he, hm, hn, hd, hr⟩ := pool_safe_implies (hi := safe_implies_freeN σs _ _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at he hm
  subst l m
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  imod allocRel_free bₜ bₛ n σs σt o (fun _ _ q => q = some 1) hn hd hr (fun _ _ _ h => h)
    $$ Halloc Hs Ht with ⟨%hd', %hr', Halloc, Hs, Ht⟩
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iexists sl(#()), ([] : List Expr), (stateUpdHeap (freeMem ⟨bₛ, o⟩ n.toNat) σs)
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs Hsim
  isplitl [Hclose Halloc]
  · iexists L
    iframe Hgs
    iapply Hclose $$ %(fun _ _ q => q = some 1) %(by simp) Halloc
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_insertN]
theorem sim_bij_insertN (π : ThreadId) (lₜ lₛ : Loc) (vsₜ vsₛ : List Val)
    (eₜ eₛ : Expr) (n : Nat) (Φ : Expr → Expr → IProp GF) (hn : n > 0)
    (ht : vsₜ.length = n) (hs : vsₛ.length = n) :
    ⊢ † lₜ …t n -∗ † lₛ …s n -∗ lₜ ↦t∗ vsₜ -∗ lₛ ↦s∗ vsₛ -∗
      ([∗list] _i ↦ vt;vs ∈ vsₜ;vsₛ, val_rel vt vs) -∗
      (lₜ ↔h lₛ -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  unfold targetFreeable sourceFreeable heapFreeable
  iintro ⟨%hdt, Hft⟩ ⟨%hds, Hfs⟩ Ht Hs Hval Hsim
  iapply sim_updateSI (Λ := simpLang)
  unfold updateSI
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, simpleInv]
  iintro %Pt %Ps %σt %σs %T ⟨HPt, HPs, Hσt, Hσs, ⟨%L, Hinv, #Hgs⟩⟩
  imod heapbij_insertN L lₜ lₛ vsₜ vsₛ n (fun _ _ q => q = some 1) hn hs ht
    (iff_of_true hdt hds) (fun _ _ _ => rfl) $$ Hinv Ht Hs Hval Hft Hfs with ⟨Hb, #Ha⟩
  imodintro
  iframe HPt HPs Hσt Hσs
  isplitl [Hb]
  · iexists ({(lₜ.block, lₛ.block)} ∪ L)
    iframe Hb Hgs
  iapply Hsim $$ Ha

@[rocq_alias simuliris.simulang.simple_inv.inv.sim_bij_insert]
theorem sim_bij_insert (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val)
    (eₜ eₛ : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ † lₜ …t 1 -∗ † lₛ …s 1 -∗ lₜ ↦t vₜ -∗ lₛ ↦s vₛ -∗ val_rel vₜ vₛ -∗
      (lₜ ↔h lₛ -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hft Hfs Ht Hs Hv
  iapply sim_bij_insertN π lₜ lₛ [vₜ] [vₛ] eₜ eₛ 1 Φ (by decide) rfl rfl
    $$ Hft Hfs [Ht] [Hs] [Hv]
  · iapply (heapPointstoVec_singleton _ lₜ 1 vₜ).mpr $$ Ht
  · iapply (heapPointstoVec_singleton _ lₛ 1 vₛ).mpr $$ Hs
  · iapply bigSepL2_singleton.mpr
    iexact Hv

end FixHeap

/-! ## Proof mode for the bijection -/

section Sim
variable {GF : BundledGFunctors} [SimpleGS GF]
local notation "simE" => simExpr (Λ := simpLang)

@[rocq_alias simuliris.simulang.simple_inv.inv.maybe_persistent]
instance maybe_persistent {GF : BundledGFunctors} (b : Bool) (P : IProp GF) [Persistent P] :
    Persistent iprop(□?b P) := by
  cases b
  · exact inferInstanceAs (Persistent P)
  · infer_instance

@[rocq_alias simuliris.simulang.simple_inv.inv.tac_bij_load]
theorem tac_bij_load {π : ThreadId} {Δ Δ' : IProp GF} {b : Bool} {Kₜ Kₛ : Ectx}
    {lₜ lₛ : Loc} {o : Order} {Φ : Expr → Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (lₜ ↔h lₛ))
    (h : ∀ vₜ vₛ, Δ ∗ □ (val_rel vₜ vₛ) ⊢
      simE Φ π (fill Kₜ (.val vₜ)) (fill Kₛ (.val vₛ))) :
    Δ ⊢ simE Φ π (fill Kₜ (.load o (.val (.lit (.loc lₜ)))))
      (fill Kₛ (.load o (.val (.lit (.loc lₛ))))) := by
  refine .trans ?_ (simExpr_bind (Λ := simpLang) Kₜ Kₛ _ _ Φ π)
  refine wand_apply (wand_entails (sim_bij_load π lₜ lₛ o _)) ?_
  refine (lookup_split_boxed hi).trans ?_
  iintro ⟨#Ha, He⟩
  ihave HΔ := He $$ Ha
  isplitr
  · iapply intuitionisticallyIf_elim $$ Ha
  iintro %t %s #Hv
  iapply simExpr_base
  iapply h t s
  iframe HΔ Hv

@[rocq_alias simuliris.simulang.simple_inv.inv.tac_bij_store]
theorem tac_bij_store {π : ThreadId} {Δ Δ' : IProp GF} {Kₜ Kₛ : Ectx} {b : Bool}
    {lₜ lₛ : Loc} {vₜ vₛ : Val} {o : Order} {Φ : Expr → Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (lₜ ↔h lₛ)) (hv : Δ ⊢ val_rel vₜ vₛ)
    (h : Δ ⊢ simE Φ π (fill Kₜ sl(#())) (fill Kₛ sl(#()))) :
    Δ ⊢ simE Φ π (fill Kₜ (.store o (.val (.lit (.loc lₜ))) (.val vₜ)))
      (fill Kₛ (.store o (.val (.lit (.loc lₛ))) (.val vₛ))) := by
  refine .trans ?_ (simExpr_bind (Λ := simpLang) Kₜ Kₛ _ _ Φ π)
  refine (persistently_entails_right (hv.trans Persistent.persistent)).trans ?_
  refine (sep_mono_left (lookup_split_boxed hi)).trans ?_
  iintro ⟨⟨#Hbij, He⟩, #Hv⟩
  ihave HΔ := He $$ Hbij
  ihave Hb := intuitionisticallyIf_elim $$ Hbij
  iapply sim_bij_store $$ Hb Hv
  iapply simExpr_base
  iapply h $$ HΔ

@[rocq_alias simuliris.simulang.simple_inv.inv.tac_bij_freeN]
theorem tac_bij_freeN {π : ThreadId} {Δ Δ' : IProp GF} {Kₜ Kₛ : Ectx} {b : Bool}
    {lₜ lₛ : Loc} {n : Int} {Φ : Expr → Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (lₜ ↔h lₛ))
    (h : Δ' ⊢ simE Φ π (fill Kₜ sl(#())) (fill Kₛ sl(#()))) :
    Δ ⊢ simE Φ π (fill Kₜ (.freeN (.val (.lit (.int n))) (.val (.lit (.loc lₜ)))))
      (fill Kₛ (.freeN (.val (.lit (.int n))) (.val (.lit (.loc lₛ))))) := by
  refine .trans ?_ (simExpr_bind (Λ := simpLang) Kₜ Kₛ _ _ Φ π)
  refine hi.mp.trans ?_
  iintro ⟨He, #Hbij⟩
  ihave H := h $$ He
  ihave Hrel := intuitionisticallyIf_elim $$ Hbij
  iapply sim_bij_free $$ Hrel
  iapply simExpr_base
  iexact H

end Sim

end Simuliris.SimuLang.SimpleInv

namespace Simuliris.SimuLang.SimpleInv

meta section
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode SimProof
open SimTactic (expect simArgs applyRule onContinuation)

/-- Select both evaluation contexts before looking up the location relation.
The shared order (or free size) is checked by the conclusion of the rule. -/
def bijApply (rule : Name) : TacticM IrisGoal := do
  toSim
  simPuresInt
  let g ← expect .simExpr
  let (_, target, source) ← simArgs g
  atFocus target none fun Kt _ =>
    atFocus source none fun Ks _ =>
      applyRule rule [(`Kₜ, Kt), (`Kₛ, Ks)] [`hi]
  return g

def nameRead (g : IrisGoal) (t s : Lean.Ident) (spec : Option HypName) : TacticM Unit := do
  if (← getLCtx).findFromUserName? t.getId |>.isSome then
    throwErrorAt t "target name {t} already exists"
  if t.getId == s.getId || ((← getLCtx).findFromUserName? s.getId).isSome then
    throwErrorAt s "source name {s} already exists"
  let (vt, m) ← (← getMainGoal).intro t.getId
  let (vs, m) ← m.intro s.getId
  m.withContext do
    Term.addLocalVarInfo t (mkFVar vt)
    Term.addLocalVarInfo s (mkFVar vs)
    let some (_, _, Δ, goal) := parseEntails? (← instantiateMVars (← m.getType))
      | throwError "expected a load continuation"
    let rel := Δ.appArg!.appArg!
    let (name, id, drop) ← allocName g spec `Hrel rel
    let hyps := Hyps.mkSep g.hyps (.mkHyp g.bi name id q(true) rel)
    let ty := IrisGoal.toExpr {g with e := _, hyps, goal}
    replaceMainGoal [← m.change ty]
    if drop then evalTactic (← `(tactic| iclear $(mkIdent name):ident))

def simLoad (t s : Lean.Ident) (spec : Option HypName) : TacticM Unit := withMainContext do
  let g ← bijApply ``tac_bij_load
  nameRead g t s spec
  simFinish

scoped elab &"sim_load" t:ident s:ident " as " h:binderIdent : tactic => simLoad t s h
scoped elab &"sim_load" t:ident s:ident : tactic => simLoad t s none

scoped elab &"sim_store" : tactic => withMainContext <| focus do
  let _ ← bijApply ``tac_bij_store
  onContinuation simFinish

scoped elab &"sim_free" : tactic => withMainContext do
  let _ ← bijApply ``tac_bij_freeN
  simFinish

end

end Simuliris.SimuLang.SimpleInv
