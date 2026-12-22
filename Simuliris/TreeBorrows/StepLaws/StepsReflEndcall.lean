/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_refl_endcall.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState

import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.Wishlist
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
import Simuliris.TreeBorrows.TreesEqual.TreesEqualEndcallLaw
import Simuliris.TreeBorrows.TreesEqual.TreesEqualEndcallLaw2

/-! Simulating owned and public end-call steps. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

-- Both rules remove an empty entry, hence no private location can depend on it.
private theorem endCall_stateRel (σₜ σₛ : State) (tsₜ tsₛ : Trees) (c : CallId)
    (Mt : TagMap) (Mₜ : TaggedHeap) (Mc : CallMap)
    (hws : StateWf σₛ) (hwt : StateWf σₜ)
    (hsnp : σₛ.snp = σₜ.snp) (hsnc : σₛ.snc = σₜ.snc) (hscs : σₛ.scs = σₜ.scs)
    (hc : c ∈ σₛ.scs) (hlook : Mc[c]? = some ∅)
    (has : treesAccessAllProtectedInitialized σₛ.scs c σₛ.strs = some tsₛ)
    (hat : treesAccessAllProtectedInitialized σₛ.scs c σₜ.strs = some tsₜ)
    (he : TreesEqual σₛ.scs .forwards tsₛ tsₜ) :
    ⊢ stateRel scRel Mt Mₜ Mc σₜ σₛ -∗ stateRel scRel Mt Mₜ (Mc.erase c)
      ⟨σₜ.shp, tsₜ, σₜ.scs \ {c}, σₜ.snp, σₜ.snc⟩
      ⟨σₛ.shp, tsₛ, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩ := by
  unfold stateRel
  iintro ⟨Hdom, -, Hnp, Hnc, -, Hloc⟩
  dsimp only
  iframe Hdom Hnp Hnc
  isplit
  · exact pure_intro (trees_equal_remove_call _ _ _ _ _ _ _ _ hws.treeUnq hwt.treeUnq
      hws.treeMoreInit hwt.treeMoreInit hws.treeCompat (by rw [hsnp, hsnc]; exact hwt.treeCompat)
      hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins (by rw [hscs]; exact hwt.treeNoActiveCousins)
      hws.treeNotDisabled (by rw [hscs]; exact hwt.treeNotDisabled) hc has hat he)
  isplit
  · ipureintro
    rw [hscs]
  iintro %l %hl
  icases Hloc $$ %l %hl with ⟨Hpl|%hpriv⟩
  · ileft
    dsimp only [pubLoc]
    iexact Hpl
  iright
  ipureintro
  obtain ⟨t, tk, htk, hheap, hkind⟩ := hpriv
  refine ⟨t, tk, htk, hheap, ?_⟩
  rcases hkind with h | ⟨c', ae, heq, M, hm, hin⟩
  · exact .inl h
  refine .inr ⟨c', ae, heq, M, ?_, hin⟩
  have hne : c' ≠ c := by
    intro heq
    subst c'
    cases Option.some.inj (hm.symm.trans hlook)
    obtain ⟨_, h, _⟩ := hin
    simp at h
  rw [lookup_erase_ne hne, hm]

private theorem endCall_tagInterp (σₜ σₛ : State) (tsₜ tsₛ : Trees) (c : CallId)
    (Mt : TagMap) (Mₜ Mₛ : TaggedHeap) (hws : StateWf σₛ) (hwt : StateWf σₜ)
    (hcs : c ∈ σₛ.scs) (hct : c ∈ σₜ.scs)
    (has : treesAccessAllProtectedInitialized σₛ.scs c σₛ.strs = some tsₛ)
    (hat : treesAccessAllProtectedInitialized σₜ.scs c σₜ.strs = some tsₜ)
    (h : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt Mₜ Mₛ ⟨σₜ.shp, tsₜ, σₜ.scs \ {c}, σₜ.snp, σₜ.snc⟩
      ⟨σₛ.shp, tsₛ, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩ := by
  refine ⟨?_, h.2⟩
  intro t tk htk
  obtain ⟨hvₜ, hvₛ, hloc, ht, hs, hag⟩ := h.1 t tk htk
  refine ⟨hvₜ, hvₛ, hloc, ?_, ?_, hag⟩
  · intro l sc hl
    exact loc_controlled_trees_access_all_protected_initialized l c sc σₜ _ t tk
      hct hat rfl rfl rfl rfl hwt (ht l sc hl)
  · intro l sc hl
    exact loc_controlled_trees_access_all_protected_initialized l c sc σₛ _ t tk
      hcs has rfl rfl rfl rfl hws (hs l sc hl)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl_endcall.sim_endcall_own]
theorem sim_endcall_own (c : CallId) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ c @@ ∅ -∗ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall (.val [.callId c])) (.endCall (.val [.callId c])) := by
  iintro Hcall Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, _⟩ := hp
  obtain ⟨c₀, he, hin, ha⟩ :=
    pool_safe_implies (hi := safe_implies_endcall Pₛ σₛ [.callId c]) hsafe hpool
  cases he
  obtain ⟨tsₛ, has⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨tsₜ, hat, heq⟩ := trees_equal_access_all_protected_initialized _ _ _ _ _ _ _
    hws.treeUnq hwt.treeUnq hwt.treeMoreInit hws.treeMoreActive hwt.treeMoreActive
    hws.treeNotDisabled (by rw [hscs]; exact hwt.treeNotDisabled)
    hws.treeNoActiveCousins (by rw [hscs]; exact hwt.treeNoActiveCousins)
    hws.treeCompat (by rw [hsnp, hsnc]; exact hwt.treeCompat) hin htrees has
  isplitr
  · exact pure_intro ⟨_, _, _, endCall_base_step Pₜ σₜ tsₜ c (hscs ▸ hin) (by rwa [← hscs])⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨ts₀, hat₀, hint, rfl, rfl, rfl⟩ := head_endCall_inv _ _ _ _ _ _ ht
  have hat' := hat
  rw [hscs] at hat'
  have he := Option.some.inj (hat₀.symm.trans hat')
  subst ts₀
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hlook := ghost_map_lookup $$ Hc Hcall
  imod ghost_map_delete $$ Hc Hcall with Hc
  imodintro
  let σₛ' : State := ⟨σₛ.shp, tsₛ, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro (endCall_base_step Pₛ σₛ tsₛ c hin has)
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  iexists Mc.erase c, Mt, Mₜ, Mₛ
  rw [partialMap_delete]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M, Hm, Hdis⟩
    iexists M
    iframe Hm
    iintro %t' %l' %hl'
    icases Hdis $$ %t' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    have hd := disabled_tag_access_all_protected_initialized _ _ _ _ _ _ _ hd' hws.treeUnq has
    exact disabled_tag_remove_call _ _ _ _ _ _ _ _ hws.treeUnq hws.treeMoreInit hws.treeCompat
      hws.treeMoreActive hws.treeNoActiveCousins hws.treeNotDisabled hin has hd
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => (LawfulSet.mem_diff.mp h).1
    · exact fun _ h => (LawfulSet.mem_diff.mp h).1
    · rfl
    · rfl
  isplit
  · iapply endCall_stateRel σₜ σₛ tsₜ tsₛ c Mt Mₜ Mc hws hwt hsnp hsnc hscs hin hlook has hat heq $$ Hrel
  isplit
  · exact pure_intro (callSetInterp_remove c Mc σₜ _ _ rfl rfl rfl rfl hwt hat' hc)
  isplit
  · exact pure_intro (endCall_tagInterp _ _ _ _ _ _ _ _ hws hwt hin hint has hat' htag)
  isplit
  · exact pure_intro (endcall_step_wf_inner hin has hws)
  · exact pure_intro (endcall_step_wf_inner hint hat' hwt)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl_endcall.sim_endcall]
theorem sim_endcall (π : ThreadId) (Φ : Expr → Expr → IProp GF) (c c' : CallId) :
    ⊢ scRel (.callId c') (.callId c) -∗ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall (.val [.callId c'])) (.endCall (.val [.callId c])) := by
  rw [scRel]
  iintro ⟨%he, #Hsc⟩ Hsim
  subst c'
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, _⟩ := hp
  obtain ⟨c₀, he, hin, ha⟩ :=
    pool_safe_implies (hi := safe_implies_endcall Pₛ σₛ [.callId c]) hsafe hpool
  cases he
  obtain ⟨tsₛ, has⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨tsₜ, hat, heq⟩ := trees_equal_access_all_protected_initialized _ _ _ _ _ _ _
    hws.treeUnq hwt.treeUnq hwt.treeMoreInit hws.treeMoreActive hwt.treeMoreActive
    hws.treeNotDisabled (by rw [hscs]; exact hwt.treeNotDisabled)
    hws.treeNoActiveCousins (by rw [hscs]; exact hwt.treeNoActiveCousins)
    hws.treeCompat (by rw [hsnp, hsnc]; exact hwt.treeCompat) hin htrees has
  isplitr
  · exact pure_intro ⟨_, _, _, endCall_base_step Pₜ σₜ tsₜ c (hscs ▸ hin) (by rwa [← hscs])⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨ts₀, hat₀, hint, rfl, rfl, rfl⟩ := head_endCall_inv _ _ _ _ _ _ ht
  have hat' := hat
  rw [hscs] at hat'
  have he := Option.some.inj (hat₀.symm.trans hat')
  subst ts₀
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  have hlt := hws.cidAgree c hin
  icases pubCid_endCall σₛ σₜ c hin hlt (hsnc ▸ hlt) $$ Hsc Hpub with ⟨Hcall, Hpub⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hlook := ghost_map_lookup $$ Hc Hcall
  imod ghost_map_delete $$ Hc Hcall with Hc
  imodintro
  let σₛ' : State := ⟨σₛ.shp, tsₛ, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro (endCall_base_step Pₛ σₛ tsₛ c hin has)
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  iexists Mc.erase c, Mt, Mₜ, Mₛ
  rw [partialMap_delete]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M, Hm, Hdis⟩
    iexists M
    iframe Hm
    iintro %t' %l' %hl'
    icases Hdis $$ %t' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    have hd := disabled_tag_access_all_protected_initialized _ _ _ _ _ _ _ hd' hws.treeUnq has
    exact disabled_tag_remove_call _ _ _ _ _ _ _ _ hws.treeUnq hws.treeMoreInit hws.treeCompat
      hws.treeMoreActive hws.treeNoActiveCousins hws.treeNotDisabled hin has hd
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · iapply endCall_stateRel σₜ σₛ tsₜ tsₛ c Mt Mₜ Mc hws hwt hsnp hsnc hscs hin hlook has hat heq $$ Hrel
  isplit
  · exact pure_intro (callSetInterp_remove c Mc σₜ _ _ rfl rfl rfl rfl hwt hat' hc)
  isplit
  · exact pure_intro (endCall_tagInterp _ _ _ _ _ _ _ _ hws hwt hin hint has hat' htag)
  isplit
  · exact pure_intro (endcall_step_wf_inner hin has hws)
  · exact pure_intro (endcall_step_wf_inner hint hat' hwt)

end Lifting
end Simuliris.TreeBorrows
