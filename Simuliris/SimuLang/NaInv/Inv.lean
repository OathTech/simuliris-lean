/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/inv.v at 669e5f6.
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
public import Simuliris.SimuLang.NaInv.NaLocs
public import Simuliris.Std.MapSeq

/-! A heap bijection with per-thread records of non-atomic accesses. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv
open SimpLang GMap Iris Iris.BI BigSepL2 NaLocsState
local stepindex Nat
local bi (IProp GF)
local notation "Col" => GMap Loc (Loc × NaLocsState)
local notation "Cols" => List Col

@[rocq_alias simuliris.simulang.na_inv.inv.naGS]
class NaGS (GF : BundledGFunctors) where
  naGS_heapGS : SHeapGS GF
  naGS_bijGS : HeapBijGS GF
  naGS_colMapG : GhostMapG GF Nat Col (GMap Nat)
  naGS_colName : GName

attribute [rocq_alias simuliris.simulang.na_inv.inv.NaGS] NaGS.mk
attribute [rocq_alias simuliris.simulang.na_inv.inv.naGS_heapGS] NaGS.naGS_heapGS
attribute [rocq_alias simuliris.simulang.na_inv.inv.naGS_bijGS] NaGS.naGS_bijGS
attribute [rocq_alias simuliris.simulang.na_inv.inv.naGS_col_mapG] NaGS.naGS_colMapG
attribute [rocq_alias simuliris.simulang.na_inv.inv.naGS_col_name] NaGS.naGS_colName
attribute [reducible, instance] NaGS.naGS_heapGS NaGS.naGS_bijGS NaGS.naGS_colMapG

section Definitions
variable {GF : BundledGFunctors} [gs : NaGS GF]

@[rocq_alias simuliris.simulang.na_inv.inv.na_locs]
def naLocs (π : ThreadId) (col : Col) : IProp GF :=
  ghost_map_elem (H := GMap Nat) gs.naGS_colName (.own 1) π col

@[rocq_alias simuliris.simulang.na_inv.inv.na_bij_interp]
def naBijInterp (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr) : IProp GF :=
  iprop(∃ L cols, ⌜List.length cols = Tₛ.length⌝ ∗ ⌜NaLocsWf cols Pₛ σₛ Tₛ⌝ ∗
    ⌜NaLocsInL cols L⌝ ∗ ghost_map_auth gs.naGS_colName (.own 1) (mapSeq 0 cols) ∗
    heapbijInterp L (fun _ => AllocRelPred cols) ∗ globalbijInterp locRel)

end Definitions

section Laws
variable {GF : BundledGFunctors} [gs : NaGS GF]

@[rocq_alias simuliris.simulang.na_inv.inv.na_bij_access]
theorem naBij_access (bₜ bₛ : Block) (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr) :
    ⊢ naBijInterp (GF := GF) Pₛ σₛ Tₛ -∗ blockRel bₜ bₛ -∗
      ∃ cols : Cols, ⌜cols.length = Tₛ.length⌝ ∗ ⌜NaLocsWf cols Pₛ σₛ Tₛ⌝ ∗
      ghost_map_auth gs.naGS_colName (.own 1) (mapSeq 0 cols) ∗
      allocRel bₜ bₛ (fun _ => AllocRelPred cols) ∗
      (∀ cols' σₛ' Tₛ', ⌜List.length cols' = List.length Tₛ'⌝ -∗ ⌜NaLocsWf cols' Pₛ σₛ' Tₛ'⌝ -∗
        ⌜∀ (π : Nat) (col : Col) (lₛ : Loc) w, cols'[π]? = some col → col[lₛ]? = some w →
          lₛ.block = bₛ ∨ ∃ col' w', cols[π]? = some col' ∧ col'[lₛ]? = some w'⌝ -∗
        ⌜∀ b' o' q, b' ≠ bₛ → AllocRelPred cols ⟨b', o'⟩ q → AllocRelPred cols' ⟨b', o'⟩ q⌝ -∗
        ghost_map_auth gs.naGS_colName (.own 1) (mapSeq 0 cols') -∗
        allocRel bₜ bₛ (fun _ => AllocRelPred cols') -∗ naBijInterp Pₛ σₛ' Tₛ') := by
  unfold naBijInterp
  iintro ⟨%L, %cols, %hlen, %hwf, %hin, Hcols, Hbij, Hgs⟩ Hrel
  iexists cols
  iframe Hcols
  isplitr
  · ipureintro
    exact hlen
  isplitr
  · ipureintro
    exact hwf
  icases heapbij_access $$ Hbij Hrel with ⟨%hb, He, Hclose⟩
  iframe He
  iintro %cols' %σs' %T' %hlen' %hwf' %hd %hp Hcols He
  iexists L, cols'
  iframe Hcols Hgs
  isplitr
  · ipureintro
    exact hlen'
  isplitr
  · ipureintro
    exact hwf'
  isplitr
  · ipureintro
    intro π col l w hc hl
    rcases hd π col l w hc hl with he | ⟨c, v, hc', hl'⟩
    · exact ⟨bₜ, he ▸ hb⟩
    · exact hin π c l v hc' hl'
  iapply Hclose $$ [] He
  ipureintro
  exact fun _ b o q _ h => hp b o q h

end Laws

scoped notation "val_rel" => genValRel locRel
scoped notation "log_rel" => genLogRel (Λ := simpLang) val_rel (fun π => naLocs π ∅)

section FixHeap
variable {GF : BundledGFunctors} [gs : NaGS GF]
local notation "simE" => simExpr (Λ := simpLang)

@[rocq_alias simuliris.simulang.na_inv.inv.na_inv]
instance naInv : SHeapInv GF where
  sheapInv := naBijInterp
  sheapExtRel π t s := iprop(naLocs π ∅ ∗ val_rel t s)
  sheapInv_pure_prim_step P σ e T π e' ht hstep := by
    unfold naBijInterp
    iintro ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
    iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    refine ⟨hlen, ?_⟩
    exact naLocsWf_pure cols P σ T π e e' hw ht hstep

@[rocq_alias simuliris.simulang.na_inv.inv.na_inv_supports_alloc]
instance naInv_supports_alloc : SHeapInvSupportsAlloc (GF := GF) where
  sheapInv_alloc P σ T n v K π hn ht _ hwf := by
    dsimp only [sheapInv, naInv, naBijInterp]
    iintro ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
    iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    refine ⟨hlen, ?_⟩
    exact naLocsWf_alloc cols P σ n T π v K hw hn ht hwf

@[rocq_alias simuliris.simulang.na_inv.inv.na_inv_supports_free]
instance naInv_supports_free : SHeapInvSupportsFree (GF := GF) where
  sheapInv_free P σ T n l K π _ ht _ _ := by
    dsimp only [sheapInv, naInv, naBijInterp]
    iintro ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
    iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    refine ⟨hlen, ?_⟩
    exact naLocsWf_free cols P σ T π n l K hw ht

@[rocq_alias simuliris.simulang.na_inv.inv.na_inv_supports_load]
instance naInv_supports_load (o : Order) : SHeapInvSupportsLoad (GF := GF) o where
  sheapInv_load P σ T l v n K π ht hl ho hs _ := by
    dsimp only [sheapInv, naInv, naBijInterp]
    iintro ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
    iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    refine ⟨hlen, ?_⟩
    exact naLocsWf_load σ l n v T π K P cols o hw hl ht ho hs hlen

@[rocq_alias simuliris.simulang.na_inv.inv.na_inv_supports_store]
instance naInv_supports_store : SHeapInvSupportsStore (GF := GF) .na1 where
  sheapInv_store P σ T l v w K π hl ht hs hwf := by
    dsimp only [sheapInv, naInv, naBijInterp]
    iintro ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
    iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    refine ⟨hlen, ?_⟩
    have hlt := (List.getElem?_eq_some_iff.mp ht).choose
    rw [← hlen] at hlt
    exact naLocsWf_store σ l v w T π K P cols cols[π] .na1 hw (List.getElem?_eq_getElem hlt)
      (.inl rfl) hl ht hs hwf hlen

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_contains_globalbij]
theorem sim_bij_contains_globalbij : SHeapInvContainsGlobalbij (GF := GF) locRel := by
  intro _ _ _
  dsimp only [sheapInv, naInv, naBijInterp]
  iintro ⟨%_, %_, _, _, _, _, _, H⟩
  iexact H

private theorem allocRelPred_insert_ne {cols : Cols} {π : Nat} {col : Col}
    {l p l' : Loc} {w : NaLocsState} {q : Option Qp} (hc : cols[π]? = some col) (hne : l' ≠ l) :
    AllocRelPred cols l' q → AllocRelPred (cols.set π (col.insert l (p, w))) l' q := by
  have ha : col.alter l (fun _ => some (p, w)) = col.insert l (p, w) := partialMap_insert col l _
  unfold AllocRelPred
  rw [← ha, combineNaLocsList_partial_alter_ne _ _ _ _ _ _ hne hc]
  exact id

private theorem col_insert_dom {cols : Cols} {π : Nat} {col : Col} {l p : Loc} {w : NaLocsState}
    (hc : cols[π]? = some col) (i : Nat) (c : Col) (k : Loc) (v : Loc × NaLocsState)
    (hi : (cols.set π (col.insert l (p, w)))[i]? = some c) (hk : c[k]? = some v) :
    k.block = l.block ∨ ∃ c' v', cols[i]? = some c' ∧ c'[k]? = some v' := by
  by_cases he : π = i
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).choose, Option.some.injEq] at hi
    subst c
    by_cases he : k = l
    · exact .inl (congrArg Loc.block he)
    · rw [lookup_insert_ne he] at hk
      exact .inr ⟨col, v, hc, hk⟩
  · rw [List.getElem?_set_ne he] at hi
    exact .inr ⟨c, v, hi, hk⟩

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_exploit_store]
theorem sim_bij_exploit_store (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (eₛ eₜ : Expr) (col : Col)
    (hr : ∀ P σ, SafeReach (Λ := simpLang) P eₛ σ (PostInEctx (Λ := simpLang) (fun e' _ =>
      ∃ w : Val, e' = Expr.store .na1 sl(#lₛ) (.val w) ∧ ∃ v, σ.heap[lₛ]? = some (.read 0, v))))
    (hl : col[lₛ]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗
      (∀ vₜ vₛ, lₜ ↦t vₜ -∗ lₛ ↦s vₛ -∗ val_rel vₜ vₛ -∗
        naLocs π (col.insert lₛ (lₜ, naExcl)) -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro #Hbij Hcol HWp
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_updateSI_strong (Λ := simpLang)
  dsimp only [updateSIStrong, stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %σt %Ps %σs %T %K ⟨HPt, HPs, Ht, Hs, Hinv⟩ %h
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.naGS_heapGS.sheapG_heapSource σs $$ Hs
  obtain ⟨_, _, ⟨_, _, _, _, _, v, hv⟩, _⟩ :=
    pool_safe_safe_reach (Λ := simpLang) π Ps T eₛ σs _ K hsafe hT (hr Ps σs)
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  have hlt := (List.getElem?_eq_some_iff.mp hc).choose
  have hr' : ∀ P σ, SafeReach (Λ := simpLang) P eₛ σ (PostInEctx (Λ := simpLang)
      (fun e' _ => ∃ w : Val, e' = Expr.store .na1 sl(#(Loc.mk bₛ o)) (.val w))) := by
    intro P σ
    refine safe_reach_mono _ _ _ _ _ (hr P σ) ?_
    exact fun _ _ h => post_in_ectx_mono _ _ _ _ h fun _ _ h' => ⟨h'.choose, h'.choose_spec.1⟩
  have hcom := naLocsWf_combined_state_store cols Ps σs T π K eₛ .na1 _ col
    hw hT (by decide) hlen hc hr'
  rw [hl] at hcom
  let cols' := cols.set π (col.insert ⟨bₛ, o⟩ (⟨bₜ, o⟩, naExcl))
  imod allocRel_remove_frac (fun _ => AllocRelPred cols') (fun _ => AllocRelPred cols)
    1 none 1 bₜ bₛ σs o v 0 hv (by
      intro q
      unfold AllocRelPred
      rw [hcom]
      exact id) (by
      unfold cols' AllocRelPred
      rw [combineNaLocsList_insert _ _ _ _ _ col hl hc, hcom]
      rfl) (fun _ _ h => allocRelPred_insert_ne hc fun he => h (congrArg Loc.idx he.symm))
    rfl (fun _ => rfl) $$ Halloc Hs with ⟨%vt, Hlₜ, Hlₛ, Hv, Halloc, Hs⟩
  imod ghost_map_update (col.insert ⟨bₛ, o⟩ (⟨bₜ, o⟩, naExcl)) $$ Hcols Hcol with ⟨Hcols, Hcol⟩
  rw [insert_mapSeq_zero _ _ _ hlt]
  imodintro
  iframe HPt HPs Ht Hs
  isplitr [HWp Hlₜ Hlₛ Hv Hcol]
  · iapply Hclose $$ %cols' %σs %T [] [] [] [] Hcols Halloc
    · ipureintro
      exact (List.length_set ..).trans hlen
    · ipureintro
      apply naLocsWf_insert_store cols Ps σs T π K _ _ col eₛ hw hwf hc _ (hr' Ps)
      rwa [Stdpp.list_insert_id hT]
    · ipureintro
      exact col_insert_dom hc
    · ipureintro
      exact fun _ _ _ h => allocRelPred_insert_ne hc fun he => h (congrArg Loc.block he)
  iapply HWp $$ Hlₜ Hlₛ Hv Hcol

private theorem read_complement {a b : Qp} (h : a + b = 1) :
    Qp.ofRat? (1 - a.val) = some b := by
  have hv := congrArg Subtype.val h
  change a.val + b.val = 1 at hv
  rw [show 1 - a.val = b.val by grind, Qp.ofRat?_val]

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_exploit_load]
theorem sim_bij_exploit_load (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (eₛ eₜ : Expr) (col : Col)
    (hr : ∀ P σ, SafeReach (Λ := simpLang) P eₛ σ (PostInEctx (Λ := simpLang) (fun e' _ =>
      e' = Expr.load .na1 sl(#lₛ) ∧ ∃ n v, σ.heap[lₛ]? = some (.read n, v))))
    (hl : col[lₛ]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗
      (∀ q vₜ vₛ, lₜ ↦t{q} vₜ -∗ lₛ ↦s{q} vₛ -∗ val_rel vₜ vₛ -∗
        naLocs π (col.insert lₛ (lₜ, naRead q)) -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro #Hbij Hcol HWp
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_updateSI_strong (Λ := simpLang)
  dsimp only [updateSIStrong, stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %σt %Ps %σs %T %K ⟨HPt, HPs, Ht, Hs, Hinv⟩ %h
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.naGS_heapGS.sheapG_heapSource σs $$ Hs
  obtain ⟨_, _, ⟨_, _, _, _, n, v, hv⟩, _⟩ :=
    pool_safe_safe_reach (Λ := simpLang) π Ps T eₛ σs _ K hsafe hT (hr Ps σs)
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  have hlt := (List.getElem?_eq_some_iff.mp hc).choose
  have hr' : ∀ P σ, SafeReach (Λ := simpLang) P eₛ σ (PostInEctx (Λ := simpLang)
      (fun e' _ => e' = Expr.load .na1 sl(#(Loc.mk bₛ o)))) := by
    intro P σ
    refine safe_reach_mono _ _ _ _ _ (hr P σ) ?_
    exact fun _ _ h => post_in_ectx_mono _ _ _ _ h fun _ _ h' => h'.1
  obtain ⟨q, hcom⟩ := naLocsWf_combined_state_load cols Ps σs T π K eₛ .na1 _ col
    hw hT (by decide) hlen hc hr'
  rw [hl] at hcom
  change combineNaLocsList cols ⟨bₛ, o⟩ = some (naRead <$> q) at hcom
  let q₁ := (q.bind fun r => Qp.ofRat? (1 - r.val)).getD 1
  let cols' := cols.set π (col.insert ⟨bₛ, o⟩ (⟨bₜ, o⟩, naRead q₁.half))
  ihave %hphys := allocRel_P_holds (fun _ => AllocRelPred cols) bₜ bₛ σs o _ hv $$ Halloc Hs
  obtain ⟨q', hphys⟩ := hphys
  unfold AllocRelPred at hphys
  rw [hcom] at hphys
  imod allocRel_remove_frac (fun _ => AllocRelPred cols') (fun _ => AllocRelPred cols)
    q₁ (some q₁.half) q₁.half bₜ bₛ σs o v n hv (by
      intro r
      unfold AllocRelPred
      rw [hcom]
      unfold q₁
      cases q with
      | none => exact id
      | some x =>
        cases r with
        | none => exact False.elim
        | some y =>
          intro h
          simp only [Option.bind_some, read_complement (a := x) (b := y) h, Option.getD_some]) (by
      unfold cols' AllocRelPred
      rw [combineNaLocsList_insert _ _ _ _ _ col hl hc, hcom]
      cases q with
      | none => exact Qp.half_add_half 1
      | some x =>
        cases q' with
        | none => exact False.elim hphys
        | some y =>
          change x + y = 1 at hphys
          change q₁.half + x + q₁.half = 1
          unfold q₁
          simp only [Option.bind_some, read_complement hphys, Option.getD_some]
          apply Subtype.ext
          simp only [Qp.val_add, Qp.val_half, Qp.val_one]
          have hv := congrArg Subtype.val hphys
          change x.val + y.val = 1 at hv
          grind) (fun _ _ h => allocRelPred_insert_ne hc fun he => h (congrArg Loc.idx he.symm))
    (Qp.half_add_half q₁).symm (by simp) $$ Halloc Hs with ⟨%vt, Hlₜ, Hlₛ, Hv, Halloc, Hs⟩
  imod ghost_map_update (col.insert ⟨bₛ, o⟩ (⟨bₜ, o⟩, naRead q₁.half)) $$ Hcols Hcol with ⟨Hcols, Hcol⟩
  rw [insert_mapSeq_zero _ _ _ hlt]
  imodintro
  iframe HPt HPs Ht Hs
  isplitr [HWp Hlₜ Hlₛ Hv Hcol]
  · iapply Hclose $$ %cols' %σs %T [] [] [] [] Hcols Halloc
    · ipureintro
      exact (List.length_set ..).trans hlen
    · ipureintro
      apply naLocsWf_insert_load cols Ps σs T π K _ _ col q₁.half eₛ hw hwf hc _ (hr' Ps)
      rwa [Stdpp.list_insert_id hT]
    · ipureintro
      exact col_insert_dom hc
    · ipureintro
      exact fun _ _ _ h => allocRelPred_insert_ne hc fun he => h (congrArg Loc.block he)
  iapply HWp $$ Hlₜ Hlₛ Hv Hcol

private theorem allocRelPred_delete_ne {cols : Cols} {π : Nat} {col : Col}
    {l l' : Loc} {q : Option Qp} (hc : cols[π]? = some col) (hne : l' ≠ l) :
    AllocRelPred cols l' q → AllocRelPred (cols.set π (col.erase l)) l' q := by
  have ha : col.alter l (fun _ => none) = col.erase l := partialMap_delete col l
  unfold AllocRelPred
  rw [← ha, combineNaLocsList_partial_alter_ne _ _ _ _ _ _ hne hc]
  exact id

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_release]
theorem sim_bij_release (ns : NaLocsState) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₛ eₜ : Expr) (col : Col) (lₛ lₜ : Loc) (vₜ vₛ : Val) :
    let q : Qp := match ns with | .naRead q => q | .naExcl => 1
    col[lₛ]? = some (lₜ, ns) →
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗ lₜ ↦t{q} vₜ -∗ lₛ ↦s{q} vₛ -∗ val_rel vₜ vₛ -∗
      (naLocs π (col.erase lₛ) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  intro q hl
  iintro #Hbij Hcol Hlₜ Hlₛ Hv HWp
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_updateSI_strong (Λ := simpLang)
  dsimp only [updateSIStrong, stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %σt %Ps %σs %T %K ⟨HPt, HPs, Ht, Hs, Hinv⟩ %h
  obtain ⟨hT, hsafe⟩ := h
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  have hlt := (List.getElem?_eq_some_iff.mp hc).choose
  let cols' := cols.set π (col.erase ⟨bₛ, o⟩)
  imod allocRel_add_frac (fun _ => AllocRelPred cols') (fun _ => AllocRelPred cols)
    q bₜ bₛ σs o vₛ vₜ (by
      intro r
      unfold AllocRelPred cols' q
      rw [combineNaLocsList_delete _ _ _ _ _ col hl hc]
      generalize combineNaLocsList _ _ = s
      rcases s with _ | (_ | (_ | a)) <;> cases ns <;> cases r <;>
        simp [combineNaLocs]
      grind) (fun _ _ h => allocRelPred_delete_ne hc fun he => h (congrArg Loc.idx he.symm))
    $$ Halloc Hlₜ Hlₛ Hv Hs with ⟨Halloc, Hs⟩
  imod ghost_map_update (col.erase ⟨bₛ, o⟩) $$ Hcols Hcol with ⟨Hcols, Hcol⟩
  rw [insert_mapSeq_zero _ _ _ hlt]
  imodintro
  iframe HPt HPs Ht Hs
  isplitr [HWp Hcol]
  · iapply Hclose $$ %cols' %σs %T [] [] [] [] Hcols Halloc
    · ipureintro
      exact (List.length_set ..).trans hlen
    · ipureintro
      exact naLocsWf_delete cols Ps σs T π _ col hw hc
    · ipureintro
      intro i c k v hi hk
      by_cases he : π = i
      · subst i
        rw [List.getElem?_set_self hlt, Option.some.injEq] at hi
        subst c
        by_cases he : k = Loc.mk bₛ o
        · exact .inl (congrArg Loc.block he)
        · rw [lookup_erase_ne he] at hk
          exact .inr ⟨col, v, hc, hk⟩
      · rw [List.getElem?_set_ne he] at hi
        exact .inr ⟨c, v, hi, hk⟩
    · ipureintro
      exact fun _ _ _ h => allocRelPred_delete_ne hc fun he => h (congrArg Loc.block he)
  iapply HWp $$ Hcol

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_store_na]
theorem sim_bij_store_na (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (Φ : Expr → Expr → IProp GF)
    (col : Col) (hl : col[lₛ]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗ val_rel vₜ vₛ -∗
      (naLocs π col -∗ simE Φ π sl(#()) sl(#())) -∗
      simE Φ π (.store .na1 sl(#lₜ) (.val vₜ)) (.store .na1 sl(#lₛ) (.val vₛ)) := by
  iintro #Hbij Hc Hv Hsim
  iapply sim_bij_exploit_store π lₜ lₛ Φ _ _ col (by
    intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P vₛ) ?_
    rintro ⟨l, v, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨vₛ, rfl, v, hv⟩)) hl $$ Hbij Hc
  iintro %vt %vs Hlt Hls Hold Hc
  iapply sourceRed_simExpr (Λ := simpLang)
  iapply sourceRed_store_na $$ Hls
  iintro Hls
  iapply sourceRed_base (Λ := simpLang)
  imodintro
  iapply targetRed_simExpr (Λ := simpLang)
  iapply targetRed_store_na $$ Hlt
  iintro Hlt
  iapply targetRed_base (Λ := simpLang)
  imodintro
  iapply sim_bij_release naExcl π Φ _ _ (col.insert lₛ (lₜ, naExcl))
    lₛ lₜ vₜ vₛ (by simp) $$ Hbij Hc Hlt Hls Hv
  iintro Hc
  rw [GMap.erase_insert, GMap.erase_eq_self hl]
  iapply Hsim $$ Hc

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_store_sc]
theorem sim_bij_store_sc (Kₜ Kₛ : Ectx) (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val)
    (Φ : Expr → Expr → IProp GF) (col : Col) (hl : col[lₛ]? = none)
    (hr : ∀ (l' t : Loc) ns P σ, col[l']? = some (t, ns) →
      SafeReach (Λ := simpLang) P (fill Kₛ sl(#())) σ (PostInEctx (Λ := simpLang) (fun e' _ =>
        ∃ w : Val, e' = match ns with
          | .naExcl => Expr.store .na1 sl(#l') (.val w)
          | .naRead _ => Expr.load .na1 sl(#l')))) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗ val_rel vₜ vₛ -∗
      (naLocs π col -∗ simE Φ π (fill Kₜ sl(#())) (fill Kₛ sl(#()))) -∗
      simE Φ π (fill Kₜ (.store .sc sl(#lₜ) (.val vₜ))) (fill Kₛ (.store .sc sl(#lₛ) (.val vₛ))) := by
  iintro #Hbij Hcol Hval Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_prim_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hinv⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.naGS_heapGS.sheapG_heapSource σs $$ Hs
  have hfill (e : Expr) : fill K (fill Kₛ e) = fill (Kₛ ++ K) e :=
    fill_comp (Λ := simpLang) K Kₛ e
  rw [hfill] at hT
  obtain ⟨l, v, he, hv⟩ := pool_safe_implies (hi := safe_implies_storeSc σs _ Ps _) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  have hcom := naLocsWf_combined_state_store cols Ps σs T π (Kₛ ++ K) _ .sc ⟨bₛ, o⟩ col
    hw hT (by decide) hlen hc (fun P σ => safe_reach_refl _ _ _ _
      (post_in_ectx_intro _ _ _ ⟨vₛ, rfl⟩))
  rw [hl] at hcom
  ihave #Hread := allocRel_read true bₜ bₛ σs σt o v (.read 0) (fun _ => AllocRelPred cols)
    hv (by
      intro q
      unfold AllocRelPred
      rw [hcom]
      exact fun h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hlook, %he, #Hv⟩
  change st = .read 0 at he
  subst st
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, _, fill_prim_step (Λ := simpLang) Pt Kₜ _ _ _ _ _
      (base_prim_step Pt _ _ _ _ _ (BaseStep.storeSc _ w vₜ σt hlook))⟩
  iintro %t %efs %σt' %hs
  obtain ⟨e', rfl, hb⟩ := base_reducible_prim_step_ctx (Λ := simpLang) Pt Kₜ _ _ _ _ _
    ⟨_, _, _, BaseStep.storeSc _ w vₜ σt hlook⟩ hs
  change BaseStep Pt _ _ _ _ _ at hb
  inv_base_step
  imod allocRel_write bₜ bₛ σs σt o v (.read 0) (.read 0) vₛ vₜ
    (fun _ => AllocRelPred cols) hv (by
      intro q
      unfold AllocRelPred
      rw [hcom]
      exact id) $$ Halloc Hs Ht Hval with ⟨Halloc, Hs, Ht⟩
  imodintro
  iexists (fill Kₛ sl(#())), ([] : List Expr),
    (stateUpdHeap (·.insert ⟨bₛ, o⟩ (.read 0, vₛ)) σs)
  isplitr
  · ipureintro
    exact fill_prim_step (Λ := simpLang) Ps Kₛ _ _ _ _ _
      (base_prim_step Ps _ _ _ _ _ (BaseStep.storeSc _ v vₛ σs hv))
  iframe HPt HPs Ht Hs
  isplitl [Hclose Hcols Halloc]
  · rw [List.append_nil, hfill]
    iapply Hclose $$ %cols [] [] [] [] Hcols Halloc
    · ipureintro
      rwa [List.length_set]
    · ipureintro
      refine naLocsWf_store σs _ v vₛ T π (Kₛ ++ K) Ps cols col .sc hw hc
        (.inr ⟨rfl, ?_⟩) hv hT hsafe hwf hlen
      intro l t ns τ hk
      rw [← hfill]
      exact fill_safe_reach (Λ := simpLang) Ps _ _ _ K (hr l t ns Ps τ hk)
    · ipureintro
      exact fun _ c _ v hi hk => .inr ⟨c, v, hi, hk⟩
    · ipureintro
      exact fun _ _ _ _ => id
  isplitl [Hsim Hcol]
  · iapply Hsim $$ Hcol
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_store_sc_empty]
theorem sim_bij_store_sc_empty (π : ThreadId) (lₜ lₛ : Loc) (vₜ vₛ : Val) (Φ : Expr → Expr → IProp GF) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π ∅ -∗ val_rel vₜ vₛ -∗
      (naLocs π ∅ -∗ simE Φ π sl(#()) sl(#())) -∗
      simE Φ π (.store .sc sl(#lₜ) (.val vₜ)) (.store .sc sl(#lₛ) (.val vₛ)) := by
  have hempty (e : Expr) : fill [] e = e := fill_empty (Λ := simpLang) e
  simpa only [hempty] using sim_bij_store_sc [] [] π lₜ lₛ vₜ vₛ Φ ∅ (by simp) (by simp)

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_store_sc_source]
theorem sim_bij_store_sc_source (π : ThreadId) (lₛ : Loc) (vₛ vₛ' : Val) (Φ : Expr → IProp GF) :
    ⊢ lₛ ↦s vₛ' -∗ naLocs π ∅ -∗
      (naLocs π ∅ -∗ lₛ ↦s vₛ -∗ sourceRed (Λ := simpLang) sl(#()) π Φ) -∗
      sourceRed (Λ := simpLang) (.store .sc sl(#lₛ) (.val vₛ)) π Φ := by
  iintro Hl Hc Hsim
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hinv⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  ihave %hwf := heapCtx_wf gs.naGS_heapGS.sheapG_heapSource σs $$ Hs
  ihave %hl := heap_read_1 gs.naGS_heapGS.sheapG_heapSource σs lₛ vₛ' $$ Hs Hl
  iexists sl(#()), (stateUpdHeap (·.insert lₛ (.read 0, vₛ)) σs)
  isplitr
  · ipureintro
    exact BaseStep.storeSc _ vₛ' vₛ σs hl
  imod heap_write gs.naGS_heapGS.sheapG_heapSource σs lₛ vₛ' vₛ (.read 0) (.read 0)
    $$ Hs Hl with ⟨Hs, Hl⟩
  iframe HPt HPs Ht Hs
  imodintro
  unfold naBijInterp naLocs
  icases Hinv with ⟨%L, %cols, %hlen, %hw, Hin, Hcols, Hbij, Hgs⟩
  ihave %hc := ghost_map_lookup $$ Hcols Hc
  rw [lookup_mapSeq_zero] at hc
  isplitr [Hsim Hc Hl]
  · iexists L, cols
    iframe Hin Hcols Hbij Hgs
    ipureintro
    rw [List.length_set]
    exact ⟨hlen, naLocsWf_store σs lₛ vₛ' vₛ T π K Ps cols ∅ .sc hw hc
      (.inr ⟨rfl, by simp⟩) hl hT hsafe hwf hlen⟩
  iapply Hsim $$ Hc Hl

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_load_na]
theorem sim_bij_load_na (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (col : Col) (hl : col[lₛ]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ naLocs π col -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load .na1 sl(#lₜ)) (.load .na1 sl(#lₛ)) := by
  iintro #Hbij Hc Hsim
  iapply sim_bij_exploit_load π lₜ lₛ Φ _ _ col (by
    intro P σ
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)) hl $$ Hbij Hc
  iintro %q %vt %vs Hlt Hls #Hv Hc
  iapply sourceRed_simExpr (Λ := simpLang)
  iapply sourceRed_load_na $$ Hls
  iintro Hls
  iapply sourceRed_base (Λ := simpLang)
  imodintro
  iapply targetRed_simExpr (Λ := simpLang)
  iapply targetRed_load_na $$ Hlt
  iintro Hlt
  iapply targetRed_base (Λ := simpLang)
  imodintro
  iapply sim_bij_release (naRead q) π Φ _ _ (col.insert lₛ (lₜ, naRead q))
    lₛ lₜ vt vs (by simp) $$ Hbij Hc Hlt Hls Hv
  iintro Hc
  rw [GMap.erase_insert, GMap.erase_eq_self hl]
  iapply Hsim $$ Hv Hc

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_load_sc]
theorem sim_bij_load_sc (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (col : Col) (hl : col[lₛ]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ naLocs π col -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load .sc sl(#lₜ)) (.load .sc sl(#lₛ)) := by
  iintro #Hbij Hcol Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hinv⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, v, m, he, hv⟩ := pool_safe_implies (hi := safe_implies_loadSc σs _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  obtain ⟨q, hcom⟩ := naLocsWf_combined_state_load cols Ps σs T π K _ .sc ⟨bₛ, o⟩ col
    hw hT (by decide) hlen hc (fun P σ => safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ rfl))
  rw [hl] at hcom
  change combineNaLocsList cols ⟨bₛ, o⟩ = some (naRead <$> q) at hcom
  ihave #Hread := allocRel_read false bₜ bₛ σs σt o v (.read m) (fun _ => AllocRelPred cols)
    hv (by
      intro r
      unfold AllocRelPred
      rw [hcom]
      cases r with
      | none => cases q <;> simp
      | some x => exact fun _ => ⟨x, rfl, trivial⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %hlook, %he, #Hv⟩
  change ∃ n, st = .read n at he
  obtain ⟨n, rfl⟩ := he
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
  isplitl [Hclose Hcols Halloc]
  · rw [List.append_nil]
    iapply Hclose $$ %cols [] [] [] [] Hcols Halloc
    · ipureintro
      rwa [List.length_set]
    · ipureintro
      exact naLocsWf_load σs _ m v T π K Ps cols .sc hw hv hT (by decide) hsafe hlen
    · ipureintro
      exact fun _ c _ v hi hk => .inr ⟨c, v, hi, hk⟩
    · ipureintro
      exact fun _ _ _ _ => id
  isplitl [Hsim Hcol]
  · iapply Hsim $$ Hv Hcol
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_load]
theorem sim_bij_load (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (col : Col) (o : Order) (hl : col[lₛ]? = none) (ho : o ≠ .na2) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ naLocs π col -∗ simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load o sl(#lₜ)) (.load o sl(#lₛ)) := by
  cases o with
  | sc => exact sim_bij_load_sc π lₜ lₛ Φ col hl
  | na1 => exact sim_bij_load_na π lₜ lₛ Φ col hl
  | na2 => contradiction

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_free]
theorem sim_bij_free (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF) (n : Int)
    (col : Col) (hl : ∀ i, 0 ≤ i ∧ i < n → col[lₛ +ₗ i]? = none) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗ (naLocs π col -∗ simE Φ π sl(#()) sl(#())) -∗
      simE Φ π (.freeN sl(#n) sl(#lₜ)) (.freeN sl(#n) sl(#lₛ)) := by
  iintro #Hbij Hcol Hsim
  rw [locRel]
  icases Hbij with ⟨Hbij, %hidx⟩
  obtain ⟨bₛ, o⟩ := lₛ
  obtain ⟨bₜ, o'⟩ := lₜ
  change o' = o at hidx
  subst o'
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hinv⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  obtain ⟨l, m, he, hm, hn, hd, hr⟩ := pool_safe_implies (hi := safe_implies_freeN σs _ _ Ps) hsafe hT
  simp only [Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at he hm
  subst l m
  icases naBij_access $$ Hinv Hbij with ⟨%cols, %hlen, %hw, Hcols, Halloc, Hclose⟩
  unfold naLocs
  ihave %hc := ghost_map_lookup $$ Hcols Hcol
  rw [lookup_mapSeq_zero] at hc
  imod allocRel_free bₜ bₛ n σs σt o (fun _ => AllocRelPred cols) hn hd hr (by
    intro q k hk
    unfold AllocRelPred
    rw [naLocsWf_combined_state_free cols Ps σs T π K _ n ⟨bₛ, o⟩ col hw hT hlen hc
      (fun _ _ => safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ rfl)) k, hl k hk]
    exact id) $$ Halloc Hs Ht with ⟨%hd', %hr', Halloc, Hs, Ht⟩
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
  iframe HPt HPs Ht Hs
  isplitl [Hclose Hcols Halloc]
  · rw [List.append_nil]
    iapply Hclose $$ %cols [] [] [] [] Hcols Halloc
    · ipureintro
      rwa [List.length_set]
    · ipureintro
      exact naLocsWf_free cols Ps σs T π n _ K hw hT
    · ipureintro
      exact fun _ c _ v hi hk => .inr ⟨c, v, hi, hk⟩
    · ipureintro
      exact fun _ _ _ _ => id
  isplitl [Hsim Hcol]
  · iapply Hsim $$ Hcol
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_fork]
theorem sim_bij_fork (π : ThreadId) (eₜ eₛ : Expr) (Ψ : Expr → Expr → IProp GF) :
    ⊢ naLocs π ∅ -∗ (naLocs π ∅ -∗ simE Ψ π sl(#()) sl(#())) -∗
      (∀ π', naLocs π' ∅ -∗
        simE (liftPost (Λ := simpLang) (fun vt vs => iprop(naLocs π' ∅ ∗ val_rel vt vs))) π' eₜ eₛ) -∗
      simE Ψ π (.fork eₜ) (.fork eₛ) := by
  iintro Hc Hval Hsim
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hinv⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  iexists sl(#()), [eₛ], σs
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs
  unfold naBijInterp heapbijInterp naLocs
  icases Hinv with ⟨%L, %cols, %hlen, %hw, %hin, Hcols, ⟨Hb, HL⟩, Hgs⟩
  imod ghost_map_insert T.length (∅ : Col) (by
    rw [lookup_mapSeq_zero, List.getElem?_eq_none (Nat.le_of_eq hlen)]) $$ Hcols with ⟨Hcols, Hnew⟩
  rw [← hlen, ← mapSeq_snoc]
  ihave %hempty := ghost_map_lookup $$ Hcols Hc
  have hlt := (List.getElem?_eq_some_iff.mp hT).choose
  rw [lookup_mapSeq_zero, List.getElem?_append_left (hlen.symm ▸ hlt)] at hempty
  imodintro
  isplitl [Hcols Hb HL Hgs]
  · iexists L, (cols ++ [∅])
    iframe Hcols Hb Hgs
    isplitr
    · ipureintro
      simp [hlen]
    isplitr
    · ipureintro
      exact naLocsWf_fork cols Ps σs T K eₛ π hw hT hempty hlen.symm
    isplitr
    · ipureintro
      intro i c l v hi hl
      by_cases h : i < cols.length
      · rw [List.getElem?_append_left h] at hi
        exact hin i c l v hi hl
      rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_singleton] at hi
      split at hi <;> cases hi
      simp at hl
    iapply BigSepS.bigSepS_impl $$ HL
    iintro !> %p %_ Hrel
    iapply allocRel_mono (fun _ => AllocRelPred (cols ++ [∅])) (fun _ => AllocRelPred cols)
      p.1 p.2 (by
        intro q o
        unfold AllocRelPred
        rw [combineNaLocsList_snoc_empty]
        exact id) $$ Hrel
  isplitl [Hval Hc]
  · iapply Hval $$ Hc
  iapply bigSepL2_singleton.mpr
  dsimp only [Nat.add_zero, extRel, sheapGS_simulirisGS, sheapExtRel, naInv, naLocs]
  iapply Hsim $$ Hnew

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_insertN]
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
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv, naBijInterp]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Hσt, Hσs, ⟨%L, %cols, %hlen, %hw, %hin, Hcols, Hinv, Hgs⟩⟩
  imod heapbij_insertN L lₜ lₛ vsₜ vsₛ n (fun _ => AllocRelPred cols) hn hs ht
    (iff_of_true hdt hds) (by
      intro o _ h
      unfold AllocRelPred
      rw [combineNaLocsList_none]
      intro i c hc
      cases he : c[lₛ +ₗ o]? with
      | none => rfl
      | some x =>
        obtain ⟨b, hb⟩ := hin i c _ _ hc he
        exact False.elim (h b hb)) $$ Hinv Ht Hs Hval Hft Hfs with ⟨Hb, #Ha⟩
  imodintro
  iframe HPt HPs Hσt Hσs
  isplitl [Hb Hcols Hgs]
  · iexists ({(lₜ.block, lₛ.block)} ∪ L), cols
    iframe Hb Hcols Hgs
    ipureintro
    exact ⟨hlen, hw, naLocsInL_extend cols L _ _ hin⟩
  iapply Hsim $$ Ha

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_insert]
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

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_freeable_ne_val]
theorem sim_bij_freeable_ne_val (l₁ : Loc) (vₜ₂ vₛ₂ : Val) (Φ : IProp GF) (n : Option Nat) :
    ⊢ val_rel vₜ₂ vₛ₂ -∗ † l₁ …?s n -∗
      (⌜match vₛ₂ with | .lit (.loc l) => l₁.block ≠ l.block | _ => True⌝ -∗ † l₁ …?s n -∗ Φ) -∗
      updateSI (Λ := simpLang) Φ := by
  unfold sourceFreeable heapFreeable updateSI
  dsimp only [stateInterp, sheapGS_simulirisGS, sheapInv, naInv, naBijInterp]
  iintro Hbij ⟨%hd, Hf⟩ HΦ %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hinv⟩
  icases Hinv with ⟨%L, %cols, %hlen, %hw, %hin, Hcols, Hb, Hgs⟩
  ihave %hne : ⌜match vₛ₂ with | .lit (.loc l) => l₁.block ≠ l.block | _ => True⌝
      $$ [Hbij Hf Hb]
  · cases vₛ₂ with
    | lit a =>
      cases a with
      | loc l =>
        icases genValRel_loc_source locRel vₜ₂ l $$ Hbij with ⟨%t, %_, Hr⟩
        iapply heapbij_blockSize_ne l₁ t l n L (fun _ => AllocRelPred cols) $$ Hr Hf Hb
      | _ => ipureintro; trivial
    | _ => ipureintro; trivial
  imodintro
  iframe HPt HPs Ht Hs
  isplitl [Hcols Hb Hgs]
  · iexists L, cols
    iframe Hcols Hb Hgs
    ipureintro
    exact ⟨hlen, hw, hin⟩
  iapply HΦ $$ %hne [Hf]
  iframe Hf
  ipureintro
  exact hd

@[rocq_alias simuliris.simulang.na_inv.inv.sim_bij_freeable_ne]
theorem sim_bij_freeable_ne (l₁ lₜ₂ lₛ₂ : Loc) (Φ : IProp GF) (n : Option Nat) :
    ⊢ lₜ₂ ↔h lₛ₂ -∗ † l₁ …?s n -∗
      (⌜l₁.block ≠ lₛ₂.block⌝ -∗ † l₁ …?s n -∗ Φ) -∗ updateSI (Λ := simpLang) Φ :=
  sim_bij_freeable_ne_val l₁ (.lit (.loc lₜ₂)) (.lit (.loc lₛ₂)) Φ n

end FixHeap

end Simuliris.SimuLang.NaInv
