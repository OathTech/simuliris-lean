/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_refl_delete.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualDealloc
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess

/-! Public deallocation on both sides of a simulation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

-- In sim_free_public a weakly protected unique location in the freed
-- block would have survived a public write to its own offset.
private theorem free_call_interp {σ : State} {Mc : CallMap} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap}
    {σₛ : State} {ts : Trees} {l : Loc} {a : Tag} {n : Nat}
    (hw : StateWf σ) (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ)
    (htag : TagInterp Mt Mₜ Mₛ σ σₛ) (hpub : Mt[a]? = some (.pub, ()))
    (hdom : ∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < (n : Int))
    (hcont : TreesContain a σ.strs l.1)
    (ha : applyWithinTrees (memoryDeallocate σ.scs a (l.2, n)) l.1 σ.strs = some ts) :
    CallSetInterp (TagIsUnq Mt Mₜ) Mc
      ⟨freeMem l n σ.shp, ts.erase l.1, σ.scs, σ.snp, σ.snc⟩ := by
  refine ⟨?_, hc.2⟩
  intro c M' hMc
  obtain ⟨hcs, hm⟩ := hc.1 c M' hMc
  refine ⟨hcs, ?_⟩
  intro t L hL
  obtain ⟨hv, hprot⟩ := hm _ _ hL
  refine ⟨hv, ?_⟩
  intro l' ps hl'
  refine tag_protected_preserved_by_delete _ _ _ _ _ _ _ _ _ _ _ _ hw.treeUnq ha hcs ?_
    (hprot _ _ hl')
  rintro it rfl hb hlu ⟨ak, hak, hhl⟩ _ hinit
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hhl
  unfold memoryDeallocate at ha
  dsimp only at ha
  rw [apply_within_trees_bind] at ha
  obtain ⟨mid, hwrite, ha⟩ := Option.bind_eq_some_iff.mp ha
  have hctrl := (htag.1 _ _ hak).2.2.2.1 _ _ hv
  refine protected_active_loc_does_not_survive_write_access σ
    ⟨σ.shp, mid, σ.scs, σ.snp, σ.snc⟩ Mt Mₜ Mc _ _ _ a t l' _ hwrite rfl rfl hw hb ?_
    hcont hc hpub ?_ ?_
  · have hp : BorStatePre l' t (.unq ak) σ := ⟨it, by rw [hb]; exact hlu, hinit⟩
    have hh := (hctrl hp).2
    change Block × Int at l l'
    have he : l +ₗ (l'.2 - l.2) = l' := by
      change (l.1, l.2 + (l'.2 - l.2)) = l'
      exact Prod.ext hb.symm (show l.2 + (l'.2 - l.2) = l'.2 by omega)
    have hf := hdom (l'.2 - l.2)
    rw [he, hh] at hf
    have hh' := hf.mp rfl
    change (l.2 : Int) ≤ l'.2 ∧ (l'.2 : Int) < l.2 + (n : Int)
    omega
  · exact ⟨_, hak, hhl, c, .weaklyNoChildren, ak, rfl, M', hMc, L, hL, hl'⟩
  · intro tg tk sc hh₁ hh₂
    exact (htag.1 _ _ hh₁).2.2.2.1 _ _ hh₂

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl_delete.sim_free_public]
theorem sim_free_public (sz sz' : Nat) (lₜ lₛ : Loc) (borₜ borₛ : Tag)
    (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ rrel (.place lₜ borₜ sz') (.place lₛ borₛ sz) -∗
      simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.free (.place lₜ borₜ sz')) (.free (.place lₛ borₛ sz)) := by
  rw [(rrel_scRel ..).to_eq]
  iintro #Hr Hsim
  ihave Hsc := and_elim_l $$ Hr
  ihave %he := and_elim_r $$ Hr
  subst sz'
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj heq
  subst lₜ borₜ
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨tsₛ, hds, hpos, hcs, has⟩ :=
    pool_safe_implies (hi := safe_implies_free Pₛ σₛ lₛ borₛ sz) hsafe hpool
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  have hmatch : ∃ tsₜ,
      applyWithinTrees (memoryDeallocate σₛ.scs borₛ (lₛ.2, sz)) lₛ.1 σₜ.strs = some tsₜ ∧
      TreesEqual σₛ.scs .forwards tsₛ tsₜ := by
    refine apply_within_trees_equal _ _ _ _ _ _ _ ?_ has htrees
    intro tr₁ tr₁' tr₂ ha₁ he' hl₁ _ hl₂
    have hc₁ : TreeContains borₛ tr₁ := by
      unfold TreesContain TreesAtBlock at hcs
      rw [hl₁] at hcs
      exact hcs
    have hu₁ := hws.treeUnq.1 _ _ hl₁
    have hu₂ := hwt.treeUnq.1 _ _ hl₂
    have hn₁ := hws.treeNoActiveCousins _ _ hl₁
    have hn₂ : NoActiveCousins σₛ.scs tr₂ := by rw [hscs]; exact hwt.treeNoActiveCousins _ _ hl₂
    have hm₁ := hws.treeMoreActive _ _ hl₁
    have hm₂ := hwt.treeMoreActive _ _ hl₂
    obtain ⟨tr₂', ha₂⟩ := Option.isSome_iff_exists.mp (tree_equal_allows_more_deallocation _ hu₁ hu₂
      (by rw [hscs]; exact hwt.treeNotDisabled _ _ hl₂) hn₁ hn₂ hm₁ hm₂ (hwt.treeMoreInit _ _ hl₂)
      he' (hu₁ _ hc₁) (Option.isSome_iff_exists.mpr ⟨_, ha₁⟩))
    exact ⟨tr₂', ha₂, tree_equal_memory_deallocate _ hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he' hc₁ ha₁ ha₂⟩
  obtain ⟨tsₜ, hat, htrees'⟩ := hmatch
  isplitr
  · ipureintro
    refine ⟨_, _, _, dealloc_base_step' Pₜ σₜ lₛ borₛ sz tsₜ hwt ?_ hpos ?_ ?_⟩
    · intro m
      rw [← hds, ← mem_dom, ← mem_dom, hd]
    · exact (trees_equal_same_tags _ _ _ _ _ _ htrees).mp hcs
    · rw [← hscs]
      exact hat
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨ts₀, hdt, _, hct, hat₀, rfl, rfl, rfl⟩ := head_free_inv _ _ _ _ _ _ _ _ ht
  rw [hscs] at hat
  have he := Option.some.inj (hat₀.symm.trans hat)
  subst ts₀
  imodintro
  let σₛ' : State := ⟨freeMem lₛ sz σₛ.shp, tsₛ.erase lₛ.1, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.free (.place lₛ borₛ sz)) σₛ (.val [.poison]) σₛ' [] :=
    dealloc_base_step' Pₛ σₛ lₛ borₛ sz tsₛ hws hds hpos hcs has
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  iexists Mc, Mt, Mₜ, Mₛ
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
    obtain ⟨hlt, hdis⟩ := hd'
    refine ⟨hlt, ?_⟩
    dsimp only [σₛ']
    by_cases he : l'.1 = lₛ.1
    · rw [he, Std.ExtTreeMap.getElem?_erase_self]
      trivial
    · rw [lookup_erase_ne he, ← (apply_within_trees_lookup _ _ _ _ has).2 _ (Ne.symm he)]
      exact hdis
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel pubLoc
    icases Hrel with ⟨-, -, -, -, -, Hloc⟩
    dsimp only [σₛ']
    isplit
    · exact pure_intro (InvAccessors.freeMem_dom σₛ σₜ lₛ sz hd)
    isplit
    · exact pure_intro (trees_equal_delete _ _ _ _ _ htrees')
    isplit
    · exact pure_intro hsnp
    isplit
    · exact pure_intro hsnc
    isplit
    · exact pure_intro hscs
    iintro %l %hh
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hh
    rcases freeMem_lookup_case l lₛ sz σₜ.shp with ⟨hne, hft⟩|⟨i, _, rfl, hm⟩
    case inr => rw [hm] at hsc; contradiction
    rw [hft] at hsc
    have hold := Option.isSome_iff_exists.mpr ⟨_, hsc⟩
    icases Hloc $$ %l %hold with ⟨Hpl|Hpriv⟩
    · ileft
      iintro %scₜ %hlu
      rw [hft, hsc] at hlu
      cases hlu
      icases Hpl $$ %sc %hsc with ⟨%scₛ, %hlu', Hsc⟩
      iexists scₛ
      iframe Hsc
      ipureintro
      rcases freeMem_lookup_case l lₛ sz σₛ.shp with ⟨_, hfs⟩|⟨i, hi, he, _⟩
      · rw [hfs, hlu']
      · exact (hne i hi he).elim
    · iright
      iexact Hpriv
  isplit
  · exact pure_intro (free_call_interp hwt hc htag hpub hdt hct hat)
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro t tk htk
    obtain ⟨ht, hs, hlocal, hct', hcs', hag⟩ := htag.1 _ _ htk
    refine ⟨ht, hs, hlocal, ?_, ?_, hag⟩
    · intro l sc hh
      refine loc_controlled_dealloc_update _ _ _ _ _ _ _ _ _ hat hwt hct ?_ (hct' l sc hh)
      rintro rfl _ rfl
      rw [hpub] at htk
      contradiction
    · intro l sc hh
      refine loc_controlled_dealloc_update _ _ _ _ _ _ _ _ _ has hws hcs ?_ (hcs' l sc hh)
      rintro rfl _ rfl
      rw [hpub] at htk
      contradiction
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

end Lifting
end Simuliris.TreeBorrows
