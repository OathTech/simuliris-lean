/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/adequacy.v at 669e5f6.
-/
module

public import Iris.Algebra.Lib.SetBij
public import Iris.Instances.Lib.SetBij
public import Iris.Instances.Lib.GhostMap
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
public import Simuliris.SimuLang.NaInv.Inv
public import Simuliris.SimuLang.NaInv.Refl

/-! The non-atomic logical relation implies contextual refinement. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv
open SimpLang GMap Iris Iris.BI Iris.COFE Iris.Algebra BigSepM
local notation "Col" => GMap Loc (Loc × NaLocsState)
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.adequacy.naGpreS]
class NaGpreS (GF : BundledGFunctors) where
  naPreHeapG : SHeapGpreS GF
  naPreBijG : HeapBijGpreS GF
  naPreColMapG : GhostMapG GF Nat Col (GMap Nat)

attribute [rocq_alias simuliris.simulang.na_inv.adequacy.Build_naGpreS] NaGpreS.mk
attribute [rocq_alias simuliris.simulang.na_inv.adequacy.na_pre_heapG] NaGpreS.naPreHeapG
attribute [rocq_alias simuliris.simulang.na_inv.adequacy.na_pre_bijG] NaGpreS.naPreBijG
attribute [rocq_alias simuliris.simulang.na_inv.adequacy.na_pre_col_mapG] NaGpreS.naPreColMapG
attribute [reducible, instance] NaGpreS.naPreHeapG NaGpreS.naPreBijG NaGpreS.naPreColMapG

@[rocq_alias simuliris.simulang.na_inv.adequacy.«naΣ»]
def naSig := sheapSig ++ heapbijSig ++ [⟨constOF (HeapView Nat (Agree (DiscreteO Col)) (GMap Nat))⟩]

@[instance, rocq_alias simuliris.simulang.na_inv.adequacy.«subG_naΣ»]
opaque subG_naSig (GF : BundledGFunctors) [h : SubG naSig GF] : NaGpreS GF := {
  naPreHeapG := @subG_sheapSig GF h.left.left
  naPreBijG := @subG_heapbijSig GF h.left.right
  naPreColMapG := ⟨SubG.elem (fs := naSig) 5⟩
}

@[rocq_alias simuliris.simulang.na_inv.adequacy.prog_rel_adequacy]
theorem progRel_adequacy (GF : BundledGFunctors) [NaGpreS GF] (pₜ pₛ : SimpLang.Prog)
    (hprog : isat (M := IResUR GF) iprop(∀ (_g : NaGS GF) (gs : GMap Ident Val),
      ⌜GMap.Forall (fun _ v => ValWf v) gs⌝ -∗
      ([∗map] f ↦ fn ∈ pₜ, f @ₜ fn) -∗
      ([∗map] f ↦ fn ∈ pₛ, f @ₛ fn) -∗
      targetGlobals (dom gs) -∗ sourceGlobals (dom gs) ==∗
      ([∗map] _n ↦ v ∈ gs, val_rel v v) ∗ progRel (Λ := simpLang) pₜ pₛ)) :
    ProgRef pₜ pₛ := by
  apply simpLang_adequacy (GF := GF)
  refine sat_mono _ _ ?_ hprog
  iintro Hprog %g %gs %hw
  imod heapbij_init (GF := GF) (fun _ => AllocRelPred [∅]) with ⟨%hb, Hbij⟩
  imod ghost_map_alloc (mapSeq 0 [(∅ : Col)]) with ⟨%γ, Hcols, Hcol⟩
  imodintro
  letI m : NaGS GF := ⟨g, hb, inferInstance, γ⟩
  iexists (naInv (GF := GF)), (locRel (GF := GF))
  ispecialize Hprog $$ %m
  iintro Hpt Hps Hmt #Hgt #Hgs
  imod Hprog $$ %gs %hw Hpt Hps Hgt Hgs with ⟨#Hvs, Hprog⟩
  imod heapbij_insert_globals (fun _ => AllocRelPred [∅]) ∅ gs (fun _ _ => rfl)
    $$ Hbij Hmt Hvs with ⟨%L, Hbij, #Hls⟩
  imodintro
  iframe Hprog
  isplitl [Hbij Hcols]
  · dsimp only [sheapInv, naInv, naBijInterp]
    iexists L, ([∅] : List Col)
    iframe Hbij Hcols
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      exact naLocsWf_init _ _ _
    isplitr
    · ipureintro
      exact naLocsInL_init L
    unfold globalbijInterp
    iexists (dom gs), (dom gs)
    iframe Hgt Hgs Hls
    ipureintro
    exact fun _ h => h
  dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, naInv, naLocs]
  rw [mapSeq, Iris.Std.LawfulFiniteMap.map_seq_cons, Iris.Std.LawfulFiniteMap.map_seq_nil]
  icases (bigSepM_insert (m := (∅ : GMap Nat Col)) (i := 0) (by rfl)).mp $$ Hcol with ⟨Hcol, -⟩
  iframe Hcol
  isplitr
  · apply pure_intro
    rfl
  iintro %_ %_ ⟨-, H⟩
  iexact H

@[rocq_alias simuliris.simulang.na_inv.adequacy.log_rel_adequacy]
theorem logRel_adequacy (GF : BundledGFunctors) [NaGpreS GF] (t s : Expr)
    (hrel : ∀ _g : NaGS GF, ⊢ log_rel t s) : CtxRef t s := by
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

end Simuliris.SimuLang.NaInv
