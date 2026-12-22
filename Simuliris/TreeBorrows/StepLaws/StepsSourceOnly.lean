/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_source_only.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualSourceRead
import Simuliris.TreeBorrows.TreesEqual.TreesEqualTransitivity
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccessBase
import Simuliris.TreeBorrows.TreesEqual.DisabledTagRejectsReadPrecisely

/-! Source-only copies from owned heaplets. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

private theorem source_range {σ : State} {t : Tag} {l : Loc} {tk : TagKind}
    {it : Item} {tr : Tree Item} {vs : Value}
    (ho : ∀ i : Nat, i < vs.length →
      BorStateOwnOn (l +ₗ i) t tk σ it tr ∧ σ.shp[l +ₗ i]? = vs[i]?) :
    ∀ z, Range'Contains (l.2, vs.length) z → BorStateOwnOn (l.1, z) t tk σ it tr := by
  intro z hz
  dsimp [Range'Contains, Loc'] at hz
  let n := (z - l.2).toNat
  have hn : n < vs.length := by dsimp [n, Loc']; omega
  have he : (l.1, z) = l +ₗ n := by
    dsimp [shiftLoc, n, Loc']
    exact Prod.ext rfl (by dsimp; omega)
  rw [he]
  exact (ho n hn).1

@[rocq_alias simuliris.tree_borrows.step_laws.steps_source_only.source_copy_any]
theorem source_copy_any (vₛ vrd : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (π : ThreadId) (Ψ : Expr → IProp GF) (tk : TagKind) (hne : sz ≠ 0)
    (hr : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrd) (hb : lhl.1 = lrd.1) :
    ⊢ t $$ᵏ tk -∗ lhl ↦s∗[tk]{t} vₛ -∗
      (∀ vres, lhl ↦s∗[tk]{t} vₛ -∗ t $$ᵏ tk -∗ ⌜vres = vrd⌝ -∗
        sourceRed (Λ := borLang) (.val vres) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place lrd t sz)) π Ψ := by
  iintro Htk Hp Hsim
  have hlen := read_range_length _ _ _ _ _ hr
  subst sz
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ lrd t vrd.length) hsafe hpool with
    ⟨vr, hvr, hcontains, haccess, _⟩ | ⟨_, _, hz⟩
  case inr => contradiction
  icases bor_interp_readN_source_after_accesss false σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl tk vrd.length
    vₛ vrd hr hb hne hcontains haccess $$ Hbor Hp Htk with ⟨%it, %tr, %ho⟩
  obtain ⟨htr, hl, hown⟩ := ho
  have hread := read_range_list_to_heaplet_read_memory_strict lhl lrd _ _ _ σₛ.shp hr hb
    (fun i hi => (hown i hi).2)
  have hrange := source_range hown
  obtain ⟨hct, ts, ha⟩ := bor_state_own_enables_read false (lrd.2, vrd.length) σₛ lrd.1 tk t hws
    (fun z hz => ⟨it, tr, hl, htr, hrange z hz⟩) hne
  let σ' : State := { σₛ with strs := ts }
  have hs : BaseStep Pₛ (.copy (.place lrd t vrd.length)) σₛ (.val vrd) σ' [] :=
    copy_base_step' Pₛ σₛ lrd t _ _ _ hws hct hread ha
  iexists Expr.val vrd, σ'
  isplitr
  · exact pure_intro hs
  have htrees' : TreesEqual σₛ.scs .forwards ts σₜ.strs := by
    have hw' := base_step_wf hs hws
    refine trees_equal_trans _ _ _ _ hws.treeNotDisabled hw'.treeUnq hws.treeUnq
      hw'.treeMoreActive hws.treeMoreActive hw'.treeNoActiveCousins hws.treeNoActiveCousins
      (trees_equal_sym _ (d := .backwards) _ _ ?_) htrees
    refine apply_within_trees_lift _ _ _ _ _ _ hws.treeUnq ha ?_
    intro tr₀ tr' ht₀ _ ha'
    have hte := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    exact tree_equal_asymmetric_read_source _ (hws.treeUnq.1 _ _ htr) hl
      (source_only_read_pre_from_bor_state_own _ _ _ _ _ _ _ hws htr hl hrange) ha'
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagSource, arrayTag]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hh := ghost_map_lookup $$ Hs Hp
  imodintro
  isplitr [Hp Htk Hsim]
  rotate_left
  · iapply Hsim $$ %vrd Hp Htk %rfl
  iframe HPt HPs
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M', Hm, Hdis⟩
    iexists M'
    iframe Hm
    iintro %tg' %l' %hl'
    icases Hdis $$ %tg' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .read)
      (r := (lrd.2, vrd.length)) hd' hct hws.treeUnq ha
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · rw [stateRel.eq_def (GF := GF) scRel Mt Mₜ Mc σₜ σ']
    dsimp only [σ']
    isplit
    · exact pure_intro hd
    isplit
    · exact pure_intro htrees'
    isplit
    · exact pure_intro hsnp
    isplit
    · exact pure_intro hsnc
    isplit
    · exact pure_intro hscs
    iintro %l %hx
    ihave Hpl := stateRel_pub_or_priv scRel Mt Mₜ Mc σₜ σₛ l $$ %hx Hrel
    dsimp only [pubLoc]
    iexact Hpl
  isplit
  · exact pure_intro hc
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro tg tk' htk
    obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 tg tk' htk
    refine ⟨hvt, hvs, hloc, hctrlₜ, ?_, hag⟩
    intro l sc hx
    exact loc_controlled_read_preserved_everywhere l sc σₛ _ _ _ _ t tg tk' false
      ha rfl rfl hws hct (hctrlₛ l sc hx)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro hwt

@[rocq_alias simuliris.tree_borrows.step_laws.steps_source_only.source_copy_in_simulation]
theorem source_copy_in_simulation (vₛ vrd vtgt : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (π : ThreadId) (Ψ : Expr → IProp GF) (tk : TagKind) (hne : sz ≠ 0)
    (hr : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrd) (hb : lhl.1 = lrd.1) :
    ⊢ willReadInSimulation vrd vtgt lrd t -∗ t $$ᵏ tk -∗ lhl ↦s∗[tk]{t} vₛ -∗
      (∀ vres, lhl ↦s∗[tk]{t} vₛ -∗ t $$ᵏ tk -∗ valueRel vtgt vres -∗
        sourceRed (Λ := borLang) (.val vres) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place lrd t sz)) π Ψ := by
  have hsz := read_range_length _ _ _ _ _ hr
  unfold willReadInSimulation
  iintro #Hrel Htk Hhl Hsim
  ihave %hlen := valueRel_length $$ Hrel
  iapply source_copy_any vₛ vrd sz lhl lrd t π Ψ tk hne hr hb $$ Htk Hhl
  iintro %vres Hhl Htk %he
  subst vres
  iapply Hsim $$ %vrd Hhl Htk Hrel

end Lifting
end Simuliris.TreeBorrows
