/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/base_logic/gen_sim_heap.v at 669e5f6.
-/
module

public import Iris.BI.Lib.GenHeap
public import Iris.Algebra.ReservationMap
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.GhostMap
public import Iris.ProofMode
public import Iris.Std.Namespaces
public import Simuliris.Std.Countable
public import Simuliris.Std.FiniteMap
public import Simuliris.Std.Seal

/-! Named ghost heaps, with distinct names and membership evidence for
source and target. The metadata uses the same reservation map as Iris.

The proof-mode adaptations follow Iris/BI/Lib/GenHeap.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Released under Apache 2.0 as
described in third_party/iris-lean/LICENSE. -/

@[expose] public section

namespace Simuliris
open Stdpp Iris Iris.BI Iris.Std Iris.Algebra Iris.OFE Iris.COFE Iris.ORA Iris.ProofMode BigSepM
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heapGpreS]
class GenHeapGpreS (L V : Type) (GF : BundledGFunctors)
    [DecidableEq L] [Pos.Countable L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L] where
  genHeapPreHeapG : GhostMapG GF L V (GMap L)
  genHeapPreMetaG : GhostMapG GF L GName (GMap L)
  genHeapPreDataG : ElemG GF (constOF MetaUR)

attribute [rocq_alias simuliris.base_logic.gen_sim_heap.Build_gen_heapGpreS] GenHeapGpreS.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_pre_heapG] GenHeapGpreS.genHeapPreHeapG
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_pre_metaG] GenHeapGpreS.genHeapPreMetaG
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_pre_dataG] GenHeapGpreS.genHeapPreDataG
attribute [reducible, instance] GenHeapGpreS.genHeapPreHeapG GenHeapGpreS.genHeapPreMetaG
  GenHeapGpreS.genHeapPreDataG

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heapGS_named]
class GenHeapGSNamed (L V : Type) (GF : BundledGFunctors) (genHeapName genMetaName : GName)
    [DecidableEq L] [Pos.Countable L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L] where
  genHeapNamedGpreS : GenHeapGpreS L V GF

attribute [rocq_alias simuliris.base_logic.gen_sim_heap.GenHeapGSNamed] GenHeapGSNamed.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_named_GpreS] GenHeapGSNamed.genHeapNamedGpreS
attribute [reducible, instance] GenHeapGSNamed.genHeapNamedGpreS

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_sim_heapGS]
class GenSimHeapGS (Lₜ Lₛ Vₜ Vₛ : Type) (GF : BundledGFunctors)
    [DecidableEq Lₛ] [Pos.Countable Lₛ] [Ord Lₛ] [Std.TransOrd Lₛ] [Std.LawfulEqOrd Lₛ]
    [DecidableEq Lₜ] [Pos.Countable Lₜ] [Ord Lₜ] [Std.TransOrd Lₜ] [Std.LawfulEqOrd Lₜ] where
  genHeapNameTarget : GName
  genMetaNameTarget : GName
  genHeapNameSource : GName
  genMetaNameSource : GName
  genHeapInGSource : GenHeapGSNamed Lₛ Vₛ GF genHeapNameSource genMetaNameSource
  genHeapInGTarget : GenHeapGSNamed Lₜ Vₜ GF genHeapNameTarget genMetaNameTarget

attribute [rocq_alias simuliris.base_logic.gen_sim_heap.GenSimHeapGS] GenSimHeapGS.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_name_target] GenSimHeapGS.genHeapNameTarget
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_meta_name_target] GenSimHeapGS.genMetaNameTarget
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_name_source] GenSimHeapGS.genHeapNameSource
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_meta_name_source] GenSimHeapGS.genMetaNameSource
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_inG_source] GenSimHeapGS.genHeapInGSource
attribute [rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_inG_target] GenSimHeapGS.genHeapInGTarget
attribute [reducible, instance] GenSimHeapGS.genHeapInGSource GenSimHeapGS.genHeapInGTarget

section Definitions
variable {L : Type} [DecidableEq L] [Pos.Countable L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L]
variable {γh γm : GName} {V : Type} {GF : BundledGFunctors} [hG : GenHeapGSNamed L V GF γh γm]

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_interp]
def genHeapInterp (σ : GMap L V) : IProp GF :=
  iprop(∃ m : GMap L GName, ⌜GMap.dom m ⊆ GMap.dom σ⌝ ∗
    (γh ↪●MAP σ) ∗ (γm ↪●MAP m))

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_def]
def pointstoDef (l : L) (dq : DFrac) (v : V) : IProp GF :=
  γh ↪◯MAP[l]{dq} v

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_aux]
opaque pointstoAux : Seal (pointstoDef (hG := hG)) := ⟨_, rfl⟩

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto]
def pointsto := (pointstoAux (hG := hG)).unseal

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_unseal]
theorem pointsto_unseal : pointsto (hG := hG) = pointstoDef (hG := hG) :=
  (pointstoAux (hG := hG)).seal_eq

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_def]
def metaTokenDef (l : L) (E : CoPset) : IProp GF :=
  iprop(∃ γ, (γm ↪◯MAP[l]{.discard} γ) ∗
    iOwn (E := hG.genHeapNamedGpreS.genHeapPreDataG) γ (ReservationMap.mkToken E))

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_aux]
opaque metaTokenAux : Seal (metaTokenDef (hG := hG)) := ⟨_, rfl⟩

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token]
def metaToken := (metaTokenAux (hG := hG)).unseal

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_unseal]
theorem metaToken_unseal : metaToken (hG := hG) = metaTokenDef (hG := hG) :=
  (metaTokenAux (hG := hG)).seal_eq

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_def]
def metaAtDef {A : Type} [DecidableEq A] [Pos.Countable A] (l : L) (N : Namespace) (x : A) : IProp GF :=
  iprop(∃ γ, (γm ↪◯MAP[l]{.discard} γ) ∗
    iOwn (E := hG.genHeapNamedGpreS.genHeapPreDataG) γ
      (.singleton (CoPset.pick (↑N)) (toAgree ⟨Pos.Countable.encode x⟩)))

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_aux]
opaque metaAtAux : Seal (@metaAtDef L _ _ _ _ _ γh γm V GF hG) := ⟨_, rfl⟩

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta]
def metaAt := @Seal.unseal _ _ (metaAtAux (hG := hG))

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_unseal]
theorem metaAt_unseal : @metaAt L _ _ _ _ _ γh γm V GF hG = @metaAtDef L _ _ _ _ _ γh γm V GF hG :=
  (metaAtAux (hG := hG)).seal_eq

end Definitions

section GenHeap
variable {L V : Type} [DecidableEq L] [Pos.Countable L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L]
variable {γh γm : GName} {GF : BundledGFunctors} [hG : GenHeapGSNamed L V GF γh γm]

local notation:50 l:50 " ↦ₕ{" dq "} " v:50 => pointsto (hG := hG) l dq v
local notation:50 l:50 " ↦ₕ□ " v:50 => pointsto (hG := hG) l DFrac.discard v
local notation:50 l:50 " ↦ₕ{#" q "} " v:50 => pointsto (hG := hG) l (DFrac.own q) v
local notation:50 l:50 " ↦ₕ " v:50 => pointsto (hG := hG) l (DFrac.own 1) v

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_timeless]
instance pointsto_timeless (l : L) (dq : DFrac) (v : V) : Timeless (l ↦ₕ{dq} v) := by
  rw [pointsto_unseal]
  unfold pointstoDef
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_fractional]
instance pointsto_fractional (l : L) (v : V) : Fractional (fun q => l ↦ₕ{#q} v) := by
  rw [pointsto_unseal]
  unfold pointstoDef
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_as_fractional]
instance pointsto_asFractional (l : L) (q : Qp) (v : V) :
    AsFractional (l ↦ₕ{#q} v) ioΦ (fun r => l ↦ₕ{#r} v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := pointsto_fractional (hG := hG) l v

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_persistent]
instance pointsto_persistent (l : L) (v : V) : Persistent (l ↦ₕ□ v) := by
  rw [pointsto_unseal]
  unfold pointstoDef
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_valid]
theorem pointsto_valid (l : L) (dq : DFrac) (v : V) :
    ⊢ l ↦ₕ{dq} v -∗ ⌜✓ dq⌝ := by
  rw [pointsto_unseal]
  unfold pointstoDef
  iintro H
  ihave %_ := ghost_map_elem_valid $$ H
  itrivial

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_valid_2]
theorem pointsto_valid_2 (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    ⊢ l ↦ₕ{dq₁} v₁ -∗ l ↦ₕ{dq₂} v₂ -∗ ⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ := by
  rw [pointsto_unseal]
  unfold pointstoDef
  iintro H₁ H₂
  ihave %_ := ghost_map_elem_valid_2 $$ [$H₁ $H₂]
  itrivial

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_agree]
theorem pointsto_agree (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    ⊢ l ↦ₕ{dq₁} v₁ -∗ l ↦ₕ{dq₂} v₂ -∗ ⌜v₁ = v₂⌝ := by
  rw [pointsto_unseal]
  unfold pointstoDef
  iintro H₁ H₂
  iapply ghost_map_elem_agree $$ [$H₁ $H₂]

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_combine_sep_gives]
instance (priority := default - 30) pointsto_combineSepGives (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    CombineSepGives (l ↦ₕ{dq₁} v₁) (l ↦ₕ{dq₂} v₂) iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := by
    iintro ⟨H₁, H₂⟩
    icases pointsto_valid_2 (hG := hG) $$ H₁ H₂ with %_
    itrivial

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_combine]
theorem pointsto_combine (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    ⊢ l ↦ₕ{dq₁} v₁ -∗ l ↦ₕ{dq₂} v₂ -∗ l ↦ₕ{dq₁ • dq₂} v₁ ∗ ⌜v₁ = v₂⌝ := by
  rw [pointsto_unseal]
  exact ghost_map_elem_combine γh l dq₁ dq₂ v₁ v₂

-- As in Iris.BI.Lib.GenHeap, try fractions first and the generic pair last.
@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_combine_as]
instance (priority := default - 15) pointsto_combineAs (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    CombineSepAs (l ↦ₕ{dq₁} v₁) (l ↦ₕ{dq₂} v₂) (l ↦ₕ{dq₁ • dq₂} v₁) where
  combine_sep_as := by
    iintro ⟨H₁, H₂⟩
    icases pointsto_combine (hG := hG) $$ H₁ H₂ with ⟨$, -⟩

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_frac_ne]
theorem pointsto_frac_ne (l₁ l₂ : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) (h : ¬ ✓ (dq₁ • dq₂)) :
    ⊢ l₁ ↦ₕ{dq₁} v₁ -∗ l₂ ↦ₕ{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ := by
  rw [pointsto_unseal]
  exact ghost_map_elem_frac_ne γh l₁ l₂ dq₁ dq₂ v₁ v₂ h

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_ne]
theorem pointsto_ne (l₁ l₂ : L) (dq₂ : DFrac) (v₁ v₂ : V) :
    ⊢ l₁ ↦ₕ v₁ -∗ l₂ ↦ₕ{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ := by
  rw [pointsto_unseal]
  exact ghost_map_elem_ne γh l₁ l₂ dq₂ v₁ v₂

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_persist]
theorem pointsto_persist (l : L) (dq : DFrac) (v : V) :
    ⊢ l ↦ₕ{dq} v ==∗ l ↦ₕ□ v := by
  rw [pointsto_unseal]
  exact ghost_map_elem_persist γh l dq v

@[rocq_alias simuliris.base_logic.gen_sim_heap.pointsto_unpersist]
theorem pointsto_unpersist (l : L) (v : V) :
    ⊢ l ↦ₕ□ v ==∗ ∃ q, l ↦ₕ{#q} v := by
  rw [pointsto_unseal]
  exact ghost_map_elem_unpersist γh l v

@[rocq_alias simuliris.base_logic.gen_sim_heap.frame_pointsto]
instance (priority := default - 5) frame_pointsto (p : Bool) (l : L) (v : V) (q₁ q₂ q : Qp)
    [FrameFractionalQp q₁ q₂ q] :
    Frame p (l ↦ₕ{#q₁} v) (l ↦ₕ{#q₂} v) (l ↦ₕ{#q} v) :=
  frame_fractional (fun r => l ↦ₕ{#r} v) q₁ q₂ q

local notation "mtok" => metaToken (hG := hG)
local notation "mval" => metaAt (hG := hG)
local notation "interp" => genHeapInterp (hG := hG)

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_timeless]
instance metaToken_timeless (l : L) (E : CoPset) : Timeless (mtok l E) := by
  rw [metaToken_unseal]
  unfold metaTokenDef
  refine @BI.exists_timeless _ _ _ _ fun γ => ?_
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_timeless]
instance metaAt_timeless {A : Type} [DecidableEq A] [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    Timeless (mval l N x) := by
  rw [metaAt_unseal]
  unfold metaAtDef
  refine @BI.exists_timeless _ _ _ _ fun γ => ?_
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_persistent]
instance metaAt_persistent {A : Type} [DecidableEq A] [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    Persistent (mval l N x) := by
  rw [metaAt_unseal]
  unfold metaAtDef
  refine @BI.exists_persistent _ _ _ _ fun γ => ?_
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_union_1]
theorem metaToken_union_1 (l : L) (E₁ E₂ : CoPset) (he : E₁ ## E₂) :
    ⊢ mtok l (E₁ ∪ E₂) -∗ mtok l E₁ ∗ mtok l E₂ := by
  rw [metaToken_unseal]
  unfold metaTokenDef
  iintro ⟨%γ, #Hγ, Hm⟩
  icases (congrArg (iOwn (E := hG.genHeapNamedGpreS.genHeapPreDataG) γ)
    (ReservationMap.token_union he).symm) $$ Hm with Hop
  icases Hop with ⟨Hm₁, Hm₂⟩
  isplitl [Hm₁]
  · iexists γ
    iframe Hγ Hm₁
  · iexists γ
    iframe Hγ Hm₂

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_union_2]
theorem metaToken_union_2 (l : L) (E₁ E₂ : CoPset) :
    ⊢ mtok l E₁ -∗ mtok l E₂ -∗ mtok l (E₁ ∪ E₂) := by
  rw [metaToken_unseal]
  unfold metaTokenDef
  iintro ⟨%γ₁, #Hγ₁, Hm₁⟩ ⟨%γ₂, #Hγ₂, Hm₂⟩
  icombine Hγ₁ Hγ₂ gives ⟨%_, %heq⟩
  subst γ₁
  icombine Hm₁ Hm₂ gives %hvalid
  have hd : E₁ ## E₂ := ReservationMap.valid_token_op_iff_disj.mp hvalid
  iexists γ₂
  iframe Hγ₂
  iapply (congrArg (iOwn (E := hG.genHeapNamedGpreS.genHeapPreDataG) γ₂)
    (ReservationMap.token_union hd))
  iapply iOwn_op
  iframe

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_union]
theorem metaToken_union (l : L) (E₁ E₂ : CoPset) (he : E₁ ## E₂) :
    mtok l (E₁ ∪ E₂) ⊣⊢ mtok l E₁ ∗ mtok l E₂ := by
  refine ⟨wand_entails (metaToken_union_1 l E₁ E₂ he), ?_⟩
  iintro ⟨Hm₁, Hm₂⟩
  iapply metaToken_union_2 (hG := hG) $$ Hm₁ Hm₂

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_token_difference]
theorem metaToken_difference (l : L) (E₁ E₂ : CoPset) (he : E₁ ⊆ E₂) :
    mtok l E₂ ⊣⊢ mtok l E₁ ∗ mtok l (E₂ \ E₁) := by
  refine .trans (.of_eq ?_) (metaToken_union l _ _ LawfulSet.disjoint_diff_right)
  rw [LawfulSet.subset_union_diff he]

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_agree]
theorem metaAt_agree {A : Type} [DecidableEq A] [Pos.Countable A] (l : L) (N : Namespace) (x₁ x₂ : A) :
    ⊢ mval l N x₁ -∗ mval l N x₂ -∗ ⌜x₁ = x₂⌝ := by
  rw [metaAt_unseal]
  unfold metaAtDef
  iintro ⟨%γ₁, Hγ₁, Hm₁⟩ ⟨%γ₂, Hγ₂, Hm₂⟩
  icombine Hγ₁ Hγ₂ gives ⟨%_, %heq⟩
  subst γ₁
  icombine Hm₁ Hm₂ gives %hvalid
  ipureintro
  rw [← ReservationMap.singleton_op, ReservationMap.valid_singleton, toAgree_op_valid_iff_eq] at hvalid
  exact Pos.encode_inj (DiscreteO.eqv_inj hvalid)

@[rocq_alias simuliris.base_logic.gen_sim_heap.meta_set]
theorem metaAt_set {A : Type} [DecidableEq A] [Pos.Countable A] (E : CoPset) (l : L) (x : A)
    (N : Namespace) (he : (↑N : CoPset) ⊆ E) :
    ⊢ mtok l E ==∗ mval l N x := by
  rw [metaToken_unseal, metaAt_unseal]
  unfold metaTokenDef metaAtDef
  iintro ⟨%γ, #Hγ, Hm⟩
  iexists γ
  iframe Hγ
  iapply iOwn_update (ReservationMap.alloc (a := toAgree (⟨Pos.Countable.encode x⟩ : DiscreteO Pos))
    (he _ (coPpick_nclose N)) Agree.toAgree_valid) $$ Hm

open GMap
open scoped Iris.Std.PartialMap

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_alloc]
theorem genHeap_alloc (σ : GMap L V) (l : L) (v : V) (hl : σ[l]? = none) :
    ⊢ interp σ ==∗ interp (σ.insert l v) ∗ l ↦ₕ v ∗ mtok l ⊤ := by
  rw [pointsto_unseal, metaToken_unseal]
  unfold genHeapInterp pointstoDef metaTokenDef
  iintro ⟨%m, %hdom, Hσ, Hm⟩
  imod ghost_map_insert l v hl $$ Hσ with ⟨Hσ, Hl⟩
  imod iOwn_alloc (E := hG.genHeapNamedGpreS.genHeapPreDataG)
    (ReservationMap.mkToken ⊤) ReservationMap.valid_token with ⟨%γ, Hγ⟩
  have hm : m[l]? = none := by
    apply Option.not_isSome_iff_eq_none.mp
    exact fun h => by simpa [hl] using hdom l (mem_dom.mpr h)
  imod ghost_map_insert_persist l γ hm $$ Hm with ⟨Hm, Hlm⟩
  rw [partialMap_insert, partialMap_insert]
  imodintro
  iframe Hl
  isplitl [Hσ Hm]
  · iexists (m.insert l γ)
    iframe
    ipureintro
    intro k hk
    by_cases he : k = l
    · simp [he]
    · rw [mem_dom, lookup_insert_ne he] at hk ⊢
      exact mem_dom.mp (hdom k (mem_dom.mpr hk))
  · iexists γ
    iframe Hlm Hγ

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_alloc_big]
theorem genHeap_alloc_big (σ σ' : GMap L V) (hd : σ' ##ₘ σ) :
    ⊢ interp σ ==∗ interp (σ' ∪ₘ σ) ∗ ([∗map] l ↦ v ∈ σ', l ↦ₕ v) ∗
      ([∗map] l ↦ _v ∈ σ', mtok l ⊤) := by
  induction σ' using GMap.inductionOn generalizing σ with
  | empty =>
    rw [GMap.union_empty_left]
    iintro Hσ
    imodintro
    iframe Hσ
    isplit <;> (iapply bigSepM_empty.mpr; itrivial)
  | insert l v σ' hl ih =>
    rw [← partialMap_insert] at hd
    have hl' : get? σ' l = none := hl
    obtain ⟨hσl, hd'⟩ := (LawfulPartialMap.disjoint_insert_left_iff hl').mp hd
    iintro Hσ
    imod ih σ hd' $$ Hσ with ⟨Hu, Hpt, Hmeta⟩
    rw [GMap.insert_union, ← partialMap_insert σ', (bigSepM_insert hl').to_eq,
      (bigSepM_insert hl').to_eq]
    have hnone : (σ' ∪ₘ σ)[l]? = none := LawfulPartialMap.get?_union_none.mpr ⟨hl, hσl⟩
    imod genHeap_alloc (hG := hG) _ l v hnone $$ Hu with ⟨Hu, Hl, Htok⟩
    imodintro
    iframe

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_valid]
theorem genHeap_valid (σ : GMap L V) (l : L) (dq : DFrac) (v : V) :
    ⊢ interp σ -∗ l ↦ₕ{dq} v -∗ ⌜σ[l]? = some v⌝ := by
  rw [pointsto_unseal]
  unfold genHeapInterp pointstoDef
  iintro ⟨%m, -, Hσ, -⟩ Hl
  icombine Hσ Hl gives %h
  ipureintro
  exact h

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_update]
theorem genHeap_update (σ : GMap L V) (l : L) (v₁ v₂ : V) :
    ⊢ interp σ -∗ l ↦ₕ v₁ ==∗ interp (σ.insert l v₂) ∗ l ↦ₕ v₂ := by
  rw [pointsto_unseal]
  unfold genHeapInterp pointstoDef
  iintro ⟨%m, %hdom, Hσ, Hm⟩ Hl
  icombine Hσ Hl gives %hl
  imod ghost_map_update v₂ $$ Hσ Hl with ⟨Hσ, Hl⟩
  rw [partialMap_insert]
  imodintro
  iframe Hl
  iexists m
  iframe
  ipureintro
  have hd : dom (σ.insert l v₂) = dom σ := by
    apply LawfulSet.ext
    intro k
    by_cases he : k = l
    · change σ[l]? = some v₁ at hl
      simp [he, hl]
    · rw [mem_dom, mem_dom, lookup_insert_ne he]
  rw [hd]
  exact hdom

end GenHeap

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_heap_init_names]
theorem genHeap_init_names {L : Type}
    [DecidableEq L] [Pos.Countable L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L]
    {V : Type} {GF : BundledGFunctors} [pre : GenHeapGpreS L V GF] (σ : GMap L V) :
    ⊢ |==> ∃ γh γm : GName,
      let hG : GenHeapGSNamed L V GF γh γm := ⟨pre⟩
      iprop(genHeapInterp (hG := hG) σ ∗
        ([∗map] l ↦ v ∈ σ, pointsto (hG := hG) l (.own 1) v) ∗
        ([∗map] l ↦ _v ∈ σ, metaToken (hG := hG) l ⊤)) := by
  imod ghost_map_alloc_empty (K := L) (V := V) with ⟨%γh, Hh⟩
  imod ghost_map_alloc_empty (K := L) (V := GName) with ⟨%γm, Hm⟩
  iexists γh, γm
  let hG : GenHeapGSNamed L V GF γh γm := ⟨pre⟩
  ihave Hinterp : genHeapInterp (hG := hG) ∅ $$ [Hh Hm]
  · unfold genHeapInterp
    iexists (∅ : GMap L GName)
    iframe Hh Hm
    ipureintro
    intro k hk
    simp at hk
  imod genHeap_alloc_big (hG := hG) ∅ σ (LawfulPartialMap.disjoint_empty_right _)
    $$ Hinterp with ⟨Hinterp, Hpt, Htok⟩
  rw [GMap.union_empty_right]
  dsimp only
  imodintro
  iframe

@[rocq_alias simuliris.base_logic.gen_sim_heap.gen_sim_heap_init]
theorem genSimHeap_init
    {Lₜ : Type} [DecidableEq Lₜ] [Pos.Countable Lₜ] [Ord Lₜ] [Std.TransOrd Lₜ] [Std.LawfulEqOrd Lₜ]
    {Lₛ : Type} [DecidableEq Lₛ] [Pos.Countable Lₛ] [Ord Lₛ] [Std.TransOrd Lₛ] [Std.LawfulEqOrd Lₛ]
    {Vₜ : Type} {GF : BundledGFunctors} [preₜ : GenHeapGpreS Lₜ Vₜ GF]
    {Vₛ : Type} [preₛ : GenHeapGpreS Lₛ Vₛ GF]
    (σₜ : GMap Lₜ Vₜ) (σₛ : GMap Lₛ Vₛ) :
    ⊢ |==> ∃ gs : GenSimHeapGS Lₜ Lₛ Vₜ Vₛ GF,
      (genHeapInterp (hG := gs.genHeapInGTarget) σₜ ∗
        ([∗map] l ↦ v ∈ σₜ, pointsto (hG := gs.genHeapInGTarget) l (.own 1) v) ∗
        ([∗map] l ↦ _v ∈ σₜ, metaToken (hG := gs.genHeapInGTarget) l ⊤)) ∗
      (genHeapInterp (hG := gs.genHeapInGSource) σₛ ∗
        ([∗map] l ↦ v ∈ σₛ, pointsto (hG := gs.genHeapInGSource) l (.own 1) v) ∗
        ([∗map] l ↦ _v ∈ σₛ, metaToken (hG := gs.genHeapInGSource) l ⊤)) := by
  imod genHeap_init_names σₜ with ⟨%γht, %γmt, Ht⟩
  imod genHeap_init_names σₛ with ⟨%γhs, %γms, Hs⟩
  iexists (⟨γht, γmt, γhs, γms, ⟨preₛ⟩, ⟨preₜ⟩⟩ : GenSimHeapGS Lₜ Lₛ Vₜ Vₛ GF)
  imodintro
  iframe

end Simuliris
