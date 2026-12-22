/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/adequacy.v at 669e5f6.
-/
module

public import Iris.Algebra.Lib.SetBij
public import Iris.Instances.Lib.SetBij
public import Simuliris.Logic.Satisfiable
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.ClosedSim
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.GenAdequacy
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenRefl
public import Simuliris.SimuLang.SimpleInv.Inv
public import Simuliris.SimuLang.SimpleInv.Refl

/-! The simple logical relation implies contextual refinement. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv
open SimpLang GMap Iris Iris.BI BigSepM
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.adequacy.simpleGpreS]
class SimpleGpreS (GF : BundledGFunctors) where
  sbijPreHeapG : SHeapGpreS GF
  sbijPreBijG : HeapBijGpreS GF

attribute [rocq_alias simuliris.simulang.simple_inv.adequacy.Build_simpleGpreS] SimpleGpreS.mk
attribute [rocq_alias simuliris.simulang.simple_inv.adequacy.sbij_pre_heapG] SimpleGpreS.sbijPreHeapG
attribute [rocq_alias simuliris.simulang.simple_inv.adequacy.sbij_pre_bijG] SimpleGpreS.sbijPreBijG
attribute [reducible, instance] SimpleGpreS.sbijPreHeapG SimpleGpreS.sbijPreBijG

@[rocq_alias simuliris.simulang.simple_inv.adequacy.«simpleΣ»]
def simpleSig := sheapSig ++ heapbijSig

@[instance, rocq_alias simuliris.simulang.simple_inv.adequacy.«subG_sbijΣ»]
opaque subG_sbijSig (GF : BundledGFunctors) [h : SubG simpleSig GF] : SimpleGpreS GF := {
  sbijPreHeapG := @subG_sheapSig GF h.left
  sbijPreBijG := @subG_heapbijSig GF h.right
}

@[rocq_alias simuliris.simulang.simple_inv.adequacy.prog_rel_adequacy]
theorem progRel_adequacy (GF : BundledGFunctors) [SimpleGpreS GF] (pₜ pₛ : SimpLang.Prog)
    (hprog : isat (M := IResUR GF) iprop(∀ (_g : SimpleGS GF) (gs : GMap Ident Val),
      ⌜GMap.Forall (fun _ v => ValWf v) gs⌝ -∗
      ([∗map] f ↦ fn ∈ pₜ, f @ₜ fn) -∗
      ([∗map] f ↦ fn ∈ pₛ, f @ₛ fn) -∗
      targetGlobals (dom gs) -∗ sourceGlobals (dom gs) ==∗
      ([∗map] _n ↦ v ∈ gs, val_rel v v) ∗ progRel (Λ := simpLang) pₜ pₛ)) :
    ProgRef pₜ pₛ := by
  apply simpLang_adequacy (GF := GF)
  refine sat_mono _ _ ?_ hprog
  iintro Hprog %g %gs %hw
  imod heapbij_init (GF := GF) (fun _ _ q => q = some 1) with ⟨%hb, Hbij⟩
  imodintro
  letI m : SimpleGS GF := ⟨g, hb⟩
  iexists (simpleInv (GF := GF)), (locRel (GF := GF))
  ispecialize Hprog $$ %m
  iintro Hpt Hps Hmt #Hgt #Hgs
  imod Hprog $$ %gs %hw Hpt Hps Hgt Hgs with ⟨#Hvs, Hprog⟩
  imod heapbij_insert_globals (fun _ _ q => q = some 1) ∅ gs (fun _ _ => rfl)
    $$ Hbij Hmt Hvs with ⟨%L, Hbij, #Hls⟩
  imodintro
  iframe Hprog
  isplitl [Hbij]
  · dsimp only [sheapInv, simpleInv]
    iexists L
    iframe Hbij
    unfold globalbijInterp
    iexists (dom gs), (dom gs)
    iframe Hgt Hgs Hls
    ipureintro
    exact fun _ h => h
  isplitr
  · apply pure_intro
    rfl
  iintro %_ %_ H
  iexact H

@[rocq_alias simuliris.simulang.simple_inv.adequacy.log_rel_adequacy]
theorem logRel_adequacy (GF : BundledGFunctors) [SimpleGpreS GF] (t s : Expr)
    (hrel : ∀ _g : SimpleGS GF, ⊢ log_rel t s) : CtxRef t s := by
  intro C fname x p hp hc hv
  apply progRel_adequacy GF
  apply isat_intro
  iintro %g %gs %hgs - - - - !>
  isplit
  · apply bigSepM_intro
    intro n v h
    exact valWf_sound locRel v (hgs n v h)
  iapply progRel_refl_insert (Λ := simpLang)
  · imodintro
    iapply logRel_func x _ _ hv
    iapply logRel_ctx C t s hc
    iapply hrel g
  iintro !> %f %fn %hfn
  obtain ⟨arg, body⟩ := fn
  obtain ⟨hw, hvars⟩ := hp f _ hfn
  iapply logRel_func arg body body ?_
  · intro y hy
    exact hvars y ((Iris.Std.LawfulSet.mem_union.mp hy).elim id id)
  iapply logRel_refl body hw

end Simuliris.SimuLang.SimpleInv
