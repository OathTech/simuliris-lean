/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/logical_heap.v at 669e5f6.
-/
module

public import Iris.Algebra.Agree
public import Iris.Algebra.Auth
public import Iris.Algebra.CMRABigOp
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.Algebra.Frac
public import Iris.Algebra.Heap
public import Iris.Algebra.Numbers
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.GhostMap
public import Iris.ProofMode
public import Simuliris.SimuLang.Lang
public import Simuliris.Std.List
public import Simuliris.Std.Seal
public import Simuliris.Iris.SubG

/-! Heap ownership with reader counts, an exclusive writer, block sizes
and agreement on the global names. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Stdpp
open Iris Iris.BI Iris.OFE Iris.COFE Iris.ORA
local stepindex Nat
local bi (IProp GF)

/-- Reader counts use the additive natural-number CMRA with constant core. -/
scoped instance natUR : UCMRA Nat := CommMonoidLike.instUCMRA
scoped instance natURDiscrete : ORA.Discrete Nat := CommMonoidLike.instDiscrete

@[rocq_alias simuliris.simulang.logical_heap.lock_stateR]
abbrev LockStateR := Csum (Excl Unit) Nat

@[rocq_alias simuliris.simulang.logical_heap.heapUR]
abbrev HeapUR := GMap Loc ((Qp × LockStateR) × Agree Val)

@[rocq_alias simuliris.simulang.logical_heap.heapG]
class HeapG (GF : BundledGFunctors) where
  heapInG : ElemG GF (constOF (Auth HeapUR))
  heapBlockSizeInG : GhostMapG GF Loc (Option Nat) (GMap Loc)
  heapGlobalsInG : ElemG GF (constOF (Agree (DiscreteO (GSet Ident))))

attribute [rocq_alias simuliris.simulang.logical_heap.HeapG] HeapG.mk
attribute [rocq_alias simuliris.simulang.logical_heap.heap_inG] HeapG.heapInG
attribute [rocq_alias simuliris.simulang.logical_heap.heap_block_size_inG] HeapG.heapBlockSizeInG
attribute [rocq_alias simuliris.simulang.logical_heap.heap_globals_inG] HeapG.heapGlobalsInG
attribute [reducible, instance] HeapG.heapInG HeapG.heapBlockSizeInG HeapG.heapGlobalsInG

@[rocq_alias simuliris.simulang.logical_heap.«heapΣ»]
def heapSig : List GFunctor.{0,0,0} :=
  [⟨constOF (Auth HeapUR)⟩,
   ⟨constOF (HeapView Loc (Agree (DiscreteO (Option Nat))) (GMap Loc))⟩,
   ⟨constOF (Agree (DiscreteO (GSet Ident)))⟩]

@[instance, rocq_alias simuliris.simulang.logical_heap.«subG_heapΣ»]
opaque subG_heapSig (GF : BundledGFunctors) [SubG heapSig GF] : HeapG GF := {
  heapInG := SubG.elem (fs := heapSig) 0
  heapBlockSizeInG := ⟨SubG.elem (fs := heapSig) 1⟩
  heapGlobalsInG := SubG.elem (fs := heapSig) 2
}

@[rocq_alias simuliris.simulang.logical_heap.heap_names]
structure HeapNames where
  heapName : GName
  heapBlockSizeName : GName
  heapGlobalsName : GName

attribute [rocq_alias simuliris.simulang.logical_heap.Build_heap_names] HeapNames.mk
attribute [rocq_alias simuliris.simulang.logical_heap.heap_name] HeapNames.heapName
attribute [rocq_alias simuliris.simulang.logical_heap.heap_block_size_name] HeapNames.heapBlockSizeName
attribute [rocq_alias simuliris.simulang.logical_heap.heap_globals_name] HeapNames.heapGlobalsName

@[rocq_alias simuliris.simulang.logical_heap.to_lock_stateR]
def toLockStateR : LockState → LockStateR
  | .read n => .inr n
  | .write => .inl (.excl ())

@[rocq_alias simuliris.simulang.logical_heap.to_heap]
def toHeap : SimpLang.Heap → HeapUR :=
  GMap.fmap fun v => ((1, toLockStateR v.1), toAgree v.2)

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_rel]
def HeapBlockSizeRel (σ : State) (hF : GMap Loc (Option Nat)) : Prop :=
  ∀ (b : Block) (i : Int) (o : Option Nat), hF[Loc.mk b i]? = some o →
    (match b with | .dyn b' => b' ∈ σ.usedDynBlocks | .global _ => True) ∧
    i = 0 ∧ 0 < o.getD 1 ∧
    ∀ j : Int, σ.heap[Loc.mk b j]?.isSome ↔ 0 ≤ j ∧ j < (o.getD 0 : Nat)

section Definitions
variable {GF : BundledGFunctors} [HeapG GF]


@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_def]
def heapPointstoDef (γ : HeapNames) (l : Loc) (st : LockState) (q : Qp) (v : Val) : IProp GF :=
  iOwn (E := HeapG.heapInG) γ.heapName
    (◯ (Iris.Std.PartialMap.singleton l ((q, toLockStateR st), toAgree v) : HeapUR))

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_aux]
opaque heapPointstoAux (γ : HeapNames) : Seal (heapPointstoDef (GF := GF) γ) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto]
def heapPointsto (γ : HeapNames) := (heapPointstoAux (GF := GF) γ).unseal

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_eq]
theorem heapPointsto_eq (γ : HeapNames) : heapPointsto (GF := GF) γ = heapPointstoDef (GF := GF) γ :=
  (heapPointstoAux (GF := GF) γ).seal_eq

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec]
def heapPointstoVec (γ : HeapNames) (l : Loc) (q : Qp) (vl : List Val) : IProp GF :=
  iprop([∗list] i ↦ v ∈ vl, heapPointsto γ (l +ₗ i) (.read 0) q v)

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_st]
def heapPointstoVecSt (γ : HeapNames) (l : Loc) (sts : List LockState) (q : Qp)
    (vl : List Val) : IProp GF :=
  iprop([∗list] i ↦ st;v ∈ sts;vl, heapPointsto γ (l +ₗ i) st q v)

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_def]
def heapBlockSizeDef (γ : HeapNames) (l : Loc) (q : Qp) (n : Option Nat) : IProp GF :=
  iprop(∃ b, ⌜l = Loc.mk b 0⌝ ∗ ghost_map_elem γ.heapBlockSizeName (.own q) l n)

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_aux]
opaque heapBlockSizeAux (γ : HeapNames) : Seal (heapBlockSizeDef (GF := GF) γ) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size]
def heapBlockSize (γ : HeapNames) := (heapBlockSizeAux (GF := GF) γ).unseal

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_eq]
theorem heapBlockSize_eq (γ : HeapNames) : heapBlockSize (GF := GF) γ = heapBlockSizeDef (GF := GF) γ :=
  (heapBlockSizeAux (GF := GF) γ).seal_eq

@[rocq_alias simuliris.simulang.logical_heap.heap_freeable]
def heapFreeable (γ : HeapNames) (l : Loc) (q : Qp) (n : Option Nat) : IProp GF :=
  iprop(⌜blockIsDyn l.block⌝ ∗ heapBlockSize γ l q n)

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_def]
def heapGlobalsDef (γ : HeapNames) (gs : GSet Ident) : IProp GF :=
  iOwn (E := HeapG.heapGlobalsInG) γ.heapGlobalsName (toAgree (DiscreteO.mk gs))

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_aux]
opaque heapGlobalsAux (γ : HeapNames) : Seal (heapGlobalsDef (GF := GF) γ) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_globals]
def heapGlobals (γ : HeapNames) := (heapGlobalsAux (GF := GF) γ).unseal

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_eq]
theorem heapGlobals_eq (γ : HeapNames) : heapGlobals (GF := GF) γ = heapGlobalsDef (GF := GF) γ :=
  (heapGlobalsAux (GF := GF) γ).seal_eq

@[rocq_alias simuliris.simulang.logical_heap.heap_global_def]
def heapGlobalDef (γ : HeapNames) (g : Ident) : IProp GF :=
  iprop(∃ gs : GSet Ident, ⌜g ∈ gs⌝ ∗ heapGlobals γ gs)

@[rocq_alias simuliris.simulang.logical_heap.heap_global_aux]
opaque heapGlobalAux (γ : HeapNames) : Seal (heapGlobalDef (GF := GF) γ) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_global]
def heapGlobal (γ : HeapNames) := (heapGlobalAux (GF := GF) γ).unseal

@[rocq_alias simuliris.simulang.logical_heap.heap_global_eq]
theorem heapGlobal_eq (γ : HeapNames) : heapGlobal (GF := GF) γ = heapGlobalDef (GF := GF) γ :=
  (heapGlobalAux (GF := GF) γ).seal_eq

@[rocq_alias simuliris.simulang.logical_heap.heap_ctx]
abbrev heapCtx (γ : HeapNames) (σ : State) : IProp GF :=
  iprop(∃ hF : GMap Loc (Option Nat),
     iOwn (E := HeapG.heapInG) γ.heapName (● toHeap σ.heap)
     ∗ ghost_map_auth γ.heapBlockSizeName (.own 1) hF
     ∗ heapGlobals γ σ.globals
     ∗ ⌜HeapBlockSizeRel σ hF⌝
     ∗ ⌜HeapWf σ⌝)

end Definitions

section ToHeap

@[rocq_alias simuliris.simulang.logical_heap.to_heap_valid]
theorem toHeap_valid (σ : SimpLang.Heap) : ✓ toHeap σ := by
  intro l
  change ✓ (toHeap σ)[l]?
  rw [toHeap, GMap.lookup_fmap]
  cases σ[l]? with
  | none => trivial
  | some a =>
    obtain ⟨st, v⟩ := a
    cases st <;> exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩

@[rocq_alias simuliris.simulang.logical_heap.lookup_to_heap_None]
theorem lookup_toHeap_none (σ : SimpLang.Heap) (l : Loc) (h : σ[l]? = none) :
    (toHeap σ)[l]? = none := by
  rw [toHeap, GMap.lookup_fmap, h]
  rfl

@[rocq_alias simuliris.simulang.logical_heap.to_heap_insert]
theorem toHeap_insert (σ : SimpLang.Heap) (l : Loc) (x : LockState) (v : Val) :
    toHeap (σ.insert l (x, v)) = (toHeap σ).insert l ((1, toLockStateR x), toAgree v) :=
  GMap.fmap_insert _ σ l (x, v)

@[rocq_alias simuliris.simulang.logical_heap.to_heap_delete]
theorem toHeap_delete (σ : SimpLang.Heap) (l : Loc) :
    toHeap (σ.erase l) = (toHeap σ).erase l :=
  GMap.fmap_delete _ σ l

end ToHeap

section Globals
variable {GF : BundledGFunctors} [HeapG GF] (γ : HeapNames)

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_persistent]
instance heapGlobals_persistent (gs : GSet Ident) : Persistent (PROP := IProp GF) (heapGlobals γ gs) := by
  rw [heapGlobals_eq, heapGlobalsDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_timeless]
instance heapGlobals_timeless (gs : GSet Ident) : Timeless (PROP := IProp GF) (heapGlobals γ gs) := by
  rw [heapGlobals_eq, heapGlobalsDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_global_persistent]
instance heapGlobal_persistent (g : Ident) : Persistent (PROP := IProp GF) (heapGlobal γ g) := by
  rw [heapGlobal_eq, heapGlobalDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_global_timeless]
instance heapGlobal_timeless (g : Ident) : Timeless (PROP := IProp GF) (heapGlobal γ g) := by
  rw [heapGlobal_eq, heapGlobalDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_global_intro]
theorem heapGlobal_intro (g : Ident) (gs : GSet Ident) (hg : g ∈ gs) :
    ⊢ heapGlobals γ gs -∗ heapGlobal γ g := by
  rw [heapGlobal_eq, heapGlobalDef]
  iintro Hgs
  iexists gs
  iframe Hgs
  ipureintro
  exact hg

@[rocq_alias simuliris.simulang.logical_heap.heap_global_intro_ctx]
theorem heapGlobal_intro_ctx (g : Ident) (σ : State) (hg : g ∈ σ.globals) :
    ⊢ heapCtx γ σ -∗ heapGlobal γ g := by
  iintro ⟨%h, -, -, Hgs, -⟩
  iapply heapGlobal_intro γ g σ.globals hg $$ Hgs

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_agree]
theorem heapGlobals_agree (gs₁ gs₂ : GSet Ident) :
    ⊢ heapGlobals γ gs₁ -∗ heapGlobals γ gs₂ -∗ ⌜gs₁ = gs₂⌝ := by
  rw [heapGlobals_eq]
  unfold heapGlobalsDef
  iintro H₁ H₂
  icombine H₁ H₂ gives %h
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp h)

@[rocq_alias simuliris.simulang.logical_heap.heap_global_in]
theorem heapGlobal_in (gs : GSet Ident) (g : Ident) :
    ⊢ heapGlobals γ gs -∗ heapGlobal γ g -∗ ⌜g ∈ gs⌝ := by
  rw [heapGlobal_eq, heapGlobalDef]
  iintro Hgs ⟨%gs', %hg, Hgs'⟩
  ihave %he := heapGlobals_agree γ gs gs' $$ Hgs Hgs'
  ipureintro
  exact he.symm ▸ hg

@[rocq_alias simuliris.simulang.logical_heap.heap_global_in_ctx]
theorem heapGlobal_in_ctx (σ : State) (g : Ident) :
    ⊢ heapCtx γ σ -∗ heapGlobal γ g -∗ ⌜g ∈ σ.globals⌝ := by
  iintro ⟨%h, -, -, Hgs, -⟩ Hg
  iapply heapGlobal_in γ σ.globals g $$ Hgs Hg

@[rocq_alias simuliris.simulang.logical_heap.heap_globals_ctx]
theorem heapGlobals_ctx (σ : State) (gs : GSet Ident) :
    ⊢ heapCtx γ σ -∗ heapGlobals γ gs -∗ ⌜gs = σ.globals⌝ := by
  iintro ⟨%h, -, -, Hgs, -⟩ Hg
  iapply heapGlobals_agree γ gs σ.globals $$ Hg Hgs

end Globals

section Heap
variable {GF : BundledGFunctors} [HeapG GF] (γ : HeapNames)
open Iris.ProofMode BigSepL BigSepL2

local notation:50 l:51 " ↦[" st "]{" q "} " v:51 => heapPointsto (GF := GF) γ l st q v
local notation:50 l:51 " ↦[" st "] " v:51 => heapPointsto (GF := GF) γ l st 1 v
local notation:50 l:51 " ↦{" q "} " v:51 => heapPointsto (GF := GF) γ l (LockState.read 0) q v
local notation:50 l:51 " ↦ " v:51 => heapPointsto (GF := GF) γ l (LockState.read 0) 1 v
local notation:50 l:51 " ↦∗[" sts "]{" q "} " vl:51 => heapPointstoVecSt (GF := GF) γ l sts q vl
local notation:50 l:51 " ↦∗[" sts "] " vl:51 => heapPointstoVecSt (GF := GF) γ l sts 1 vl
local notation:50 l:51 " ↦∗{" q "} " vl:51 => heapPointstoVec (GF := GF) γ l q vl
local notation:50 l:51 " ↦∗ " vl:51 => heapPointstoVec (GF := GF) γ l 1 vl
local notation "block_size" => heapBlockSize (GF := GF) γ
local notation:50 "†{" q "} " l:51 " …? " n:51 => heapFreeable (GF := GF) γ l q n
local notation:50 "† " l:51 " …? " n:51 => heapFreeable (GF := GF) γ l 1 n

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_timeless]
instance heapPointsto_timeless (l st q v) : Timeless (l ↦[st]{q} v) := by
  rw [heapPointsto_eq, heapPointstoDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_split]
theorem heapPointsto_split (l : Loc) (n : Nat) (q : Qp) (n₁ : Nat) (q₁ : Qp) (n₂ : Nat)
    (q₂ : Qp) (v : Val) (hn : n = n₁ + n₂) (hq : q = q₁ + q₂) :
    l ↦[.read n]{q} v ⊣⊢ l ↦[.read n₁]{q₁} v ∗ l ↦[.read n₂]{q₂} v := by
  subst n q
  rw [heapPointsto_eq]
  unfold heapPointstoDef
  refine .trans ?_ iOwn_op
  apply BIBase.BiEntails.of_eq
  rw [← Auth.frag_op, Iris.Heap.singleton_op_singleton, Prod.mk_op_mk, Agree.idemp]
  rfl

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_combine_0]
theorem heapPointsto_combine_0 (l : Loc) (q₁ q₂ : Qp) (v : Val) (st : LockState) :
    l ↦{q₁} v ⊢ l ↦[st]{q₂} v -∗ l ↦[st]{q₁ + q₂} v := by
  apply wand_intro
  rw [heapPointsto_eq]
  unfold heapPointstoDef
  refine iOwn_op.mpr.trans ?_
  rw [← Auth.frag_op, Iris.Heap.singleton_op_singleton, Prod.mk_op_mk, Agree.idemp]
  cases st with
  | read n =>
    rw [Prod.mk_op_mk]
    change iOwn (E := HeapG.heapInG) γ.heapName
      (◯ (Iris.Std.PartialMap.singleton l ((q₁ + q₂, toLockStateR (.read (0 + n))), toAgree v) : HeapUR)) ⊢ _
    rw [Nat.zero_add]
  | write =>
    refine iOwn_cmraValid.trans ?_
    iintro %hv
    rw [Auth.frag_valid, Iris.Heap.singleton_valid_iff, Prod.mk_valid] at hv
    exact False.elim hv.1.2

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_fractional]
instance heapPointsto_fractional (l : Loc) (v : Val) : Fractional (fun q => l ↦{q} v) where
  fractional p q := heapPointsto_split γ l 0 _ 0 p 0 q v rfl rfl

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_as_fractional]
instance heapPointsto_asFractional (l : Loc) (q : Qp) (v : Val) :
    AsFractional (l ↦{q} v) ioΦ (fun q => l ↦{q} v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := heapPointsto_fractional γ l v

@[rocq_alias simuliris.simulang.logical_heap.frame_heap_pointsto]
instance (priority := default - 5) frame_heapPointsto (p : Bool) (l : Loc) (v : Val)
    (q₁ q₂ q : Qp) [FrameFractionalQp q₁ q₂ q] :
    Frame p (l ↦{q₁} v) (l ↦{q₂} v) (l ↦{q} v) :=
  frame_fractional (fun r => l ↦{r} v) q₁ q₂ q

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_timeless]
instance heapPointstoVec_timeless (l : Loc) (sts : List LockState) (q : Qp) (vl : List Val) :
    Timeless (l ↦∗[sts]{q} vl) := by
  unfold heapPointstoVecSt
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_fractional]
instance heapPointstoVec_fractional (l : Loc) (vl : List Val) :
    Fractional (fun q => l ↦∗{q} vl) where
  fractional p q := by
    unfold heapPointstoVec
    refine .trans ?_ bigSepL_sep_eqv
    constructor
    · exact bigSepL_mono fun _ => (heapPointsto_fractional γ _ _ |>.fractional p q).mp
    · exact bigSepL_mono fun _ => (heapPointsto_fractional γ _ _ |>.fractional p q).mpr

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_as_fractional]
instance heapPointstoVec_asFractional (l : Loc) (q : Qp) (vl : List Val) :
    AsFractional (l ↦∗{q} vl) ioΦ (fun q => l ↦∗{q} vl) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := heapPointstoVec_fractional γ l vl

@[rocq_alias simuliris.simulang.logical_heap.frame_heap_pointsto_vec]
instance (priority := default - 5) frame_heapPointstoVec (p : Bool) (l : Loc) (vl : List Val)
    (q₁ q₂ q : Qp) [FrameFractionalQp q₁ q₂ q] :
    Frame p (l ↦∗{q₁} vl) (l ↦∗{q₂} vl) (l ↦∗{q} vl) :=
  frame_fractional (fun r => l ↦∗{r} vl) q₁ q₂ q

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_timeless]
instance heapBlockSize_timeless (q : Qp) (b : Loc) (n : Option Nat) : Timeless (block_size b q n) := by
  rw [heapBlockSize_eq, heapBlockSizeDef]
  infer_instance

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_agree]
theorem heapPointsto_agree (l : Loc) (q₁ q₂ : Qp) (v₁ v₂ : Val) (st₁ st₂ : LockState) :
    l ↦[st₁]{q₁} v₁ ∗ l ↦[st₂]{q₂} v₂ ⊢ ⌜v₁ = v₂⌝ := by
  rw [heapPointsto_eq]
  unfold heapPointstoDef
  refine iOwn_op.mpr.trans ?_
  rw [← Auth.frag_op]
  refine iOwn_cmraValid.trans (internalCmraValid_discrete.mp.trans ?_)
  refine pure_elim _ .rfl fun h => ?_
  rw [Auth.frag_valid, Iris.Heap.singleton_op_singleton, Prod.mk_op_mk,
    Iris.Heap.singleton_valid_iff] at h
  exact pure_intro (toAgree_op_valid_iff_eq.mp h.2)

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_valid]
theorem heapPointsto_valid (l : Loc) (q : Qp) (v : Val) (st : LockState) :
    l ↦[st]{q} v ⊢ ⌜q ≤ 1⌝ := by
  rw [heapPointsto_eq, heapPointstoDef]
  refine iOwn_cmraValid.trans ?_
  iintro %h
  ipureintro
  rw [Auth.frag_valid, Iris.Heap.singleton_valid_iff, Prod.mk_valid, Prod.mk_valid] at h
  exact h.1.1

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_ne]
theorem heapPointsto_ne (l₁ l₂ : Loc) (q : Qp) (v₁ v₂ : Val) :
    ⊢ l₁ ↦ v₁ -∗ l₂ ↦{q} v₂ -∗ ⌜l₁ ≠ l₂⌝ := by
  by_cases he : l₁ = l₂
  · subst l₂
    iintro H₁ H₂
    ihave %hv := heapPointsto_agree γ l₁ 1 q v₁ v₂ _ _ $$ [$H₁ $H₂]
    subst v₂
    icombine H₁ H₂ as H
    ihave %h := heapPointsto_valid γ l₁ (1 + q) v₁ _ $$ H
    have hlt : (1 : Qp) < 1 + q := Qp.lt_iff_exists_add.mpr ⟨q, rfl⟩
    exact False.elim (Rat.not_le.mpr (Qp.lt_iff.mp hlt) (Qp.le_iff.mp h))
  · iintro _ _
    ipureintro
    exact he

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_nil]
theorem heapPointstoVec_nil (l : Loc) (q : Qp) : l ↦∗{q} [] ⊣⊢ True :=
  true_emp.symm

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_app]
theorem heapPointstoVec_app (l : Loc) (q : Qp) (vl₁ vl₂ : List Val) :
    l ↦∗{q} (vl₁ ++ vl₂) ⊣⊢ l ↦∗{q} vl₁ ∗ (l +ₗ vl₁.length) ↦∗{q} vl₂ := by
  unfold heapPointstoVec
  refine bigSepL_append.trans (sep_congr .rfl ?_)
  apply BIBase.BiEntails.of_eq
  apply congrArg (fun f => bigSepL f vl₂)
  funext k v
  rw [locAdd_assoc, Nat.add_comm k, Int.natCast_add]

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_singleton]
theorem heapPointstoVec_singleton (l : Loc) (q : Qp) (v : Val) :
    l ↦∗{q} [v] ⊣⊢ l ↦{q} v := by
  unfold heapPointstoVec
  refine bigSepL_singleton.trans ?_
  simp only [Int.natCast_zero, locAdd_zero]
  exact .rfl

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_cons]
theorem heapPointstoVec_cons (l : Loc) (q : Qp) (v : Val) (vl : List Val) :
    l ↦∗{q} (v :: vl) ⊣⊢ l ↦{q} v ∗ (l +ₗ 1) ↦∗{q} vl :=
  (heapPointstoVec_app γ l q [v] vl).trans (sep_congr (heapPointstoVec_singleton γ l q v) .rfl)

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_op]
theorem heapPointstoVec_op (l : Loc) (q₁ q₂ : Qp) (vl₁ vl₂ : List Val)
    (hlen : vl₁.length = vl₂.length) :
    l ↦∗{q₁} vl₁ ∗ l ↦∗{q₂} vl₂ ⊣⊢ ⌜vl₁ = vl₂⌝ ∧ l ↦∗{q₁ + q₂} vl₁ := by
  have h := (forall₂_same_length vl₁ vl₂).mpr hlen
  constructor
  · clear hlen
    induction h generalizing l with
    | nil =>
      iintro _
      isplit
      · ipureintro
        rfl
      · iapply (heapPointstoVec_nil γ l _).mpr
        itrivial
    | @cons v₁ v₂ vs₁ vs₂ _ _ ih =>
      rw [(heapPointstoVec_cons γ l q₁ v₁ vs₁).to_eq, (heapPointstoVec_cons γ l q₂ v₂ vs₂).to_eq,
        (heapPointstoVec_cons γ l (q₁ + q₂) v₁ vs₁).to_eq]
      iintro ⟨⟨Hv₁, Hvs₁⟩, ⟨Hv₂, Hvs₂⟩⟩
      icases ih (l +ₗ 1) $$ [$Hvs₁ $Hvs₂] with ⟨%he, Hvs⟩
      subst vs₂
      ihave %hv := heapPointsto_agree γ l q₁ q₂ v₁ v₂ _ _ $$ [$Hv₁ $Hv₂]
      subst v₂
      isplit
      · ipureintro
        rfl
      · iframe Hvs Hv₁ Hv₂
  · iintro ⟨%he, ⟨$, H₂⟩⟩
    subst vl₂
    iexact H₂

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_st_length]
theorem heapPointstoVecSt_length (l : Loc) (q : Qp) (vl : List Val) (sts : List LockState) :
    l ↦∗[sts]{q} vl ⊢ ⌜sts.length = vl.length⌝ := by
  unfold heapPointstoVecSt
  exact bigSepL2_length

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_to_st]
theorem heapPointstoVec_to_st (l : Loc) (q : Qp) (vl : List Val) :
    l ↦∗{q} vl ⊣⊢ l ↦∗[List.replicate vl.length (.read 0)]{q} vl := by
  unfold heapPointstoVec heapPointstoVecSt
  apply BIBase.BiEntails.symm
  exact bigSepL2_replicate_left

open Iris.Algebra Iris.Std.PartialMap

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_combine]
theorem heapPointstoVec_combine (l : Loc) (q : Qp) (vl : List Val) (hne : vl ≠ []) :
    l ↦∗{q} vl ⊣⊢ iOwn (E := HeapG.heapInG) γ.heapName
      (◯ ([^ op list] i ↦ v ∈ vl, (singleton (l +ₗ i) ((q, .inr 0), toAgree v) : HeapUR))) := by
  unfold heapPointstoVec
  rw [heapPointsto_eq, Auth.bigOpL_frag]
  unfold heapPointstoDef
  apply BIBase.BiEntails.symm
  exact bigOpL_iOwn _ _ _ hne

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_vec_st_combine]
theorem heapPointstoVecSt_combine (l : Loc) (q : Qp) (vl : List Val) (sts : List LockState)
    (hne : vl ≠ []) (hlen : sts.length = vl.length) :
    l ↦∗[sts]{q} vl ⊣⊢ iOwn (E := HeapG.heapInG) γ.heapName
      (◯ ([^ op list] i ↦ v ∈ sts.zip vl,
        (singleton (l +ₗ i) ((q, toLockStateR v.1), toAgree v.2) : HeapUR))) := by
  unfold heapPointstoVecSt
  rw [heapPointsto_eq, Auth.bigOpL_frag]
  unfold heapPointstoDef
  have hzip : sts.zip vl ≠ [] := by
    cases vl <;> cases sts <;> simp_all
  refine .trans ?_ (bigOpL_iOwn _ _ _ hzip).symm
  refine bigSepL2_alt.trans ?_
  have ht : (⌜sts.length = vl.length⌝ ⊣⊢@{IProp GF} True) := by
    constructor
    · iintro _
      itrivial
    · iintro _
      ipureintro
      exact hlen
  rw [ht.to_eq]
  exact BI.true_and

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_idx]
theorem heapBlockSize_idx (l : Loc) (q : Qp) (n : Option Nat) :
    ⊢ block_size l q n -∗ ⌜l.idx = 0⌝ := by
  rw [heapBlockSize_eq, heapBlockSizeDef]
  iintro ⟨%b, %hl, -⟩
  ipureintro
  rw [hl]

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_excl]
theorem heapBlockSize_excl (l l' : Loc) (n n' : Option Nat) (he : l.block = l'.block) :
    ⊢ block_size l 1 n -∗ block_size l' 1 n' -∗ False := by
  rw [heapBlockSize_eq]
  unfold heapBlockSizeDef
  iintro ⟨%b, %hl, Hl⟩ ⟨%b', %hl', Hl'⟩
  subst l l'
  change b = b' at he
  subst b'
  icombine Hl Hl' gives %h
  have hlt := DFrac.valid_own_op h.1
  exact False.elim (Rat.lt_irrefl (a := 1) hlt)

open GMap
open Iris.Std (LawfulSet)

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_rel_stable]
theorem heapBlockSizeRel_stable (σ : State) (h : GMap Loc (Option Nat)) (l : Loc)
    (p : LockState × Val) (hr : HeapBlockSizeRel σ h) (hl : σ.heap[l]?.isSome) :
    HeapBlockSizeRel (stateUpdHeap (·.insert l p) σ) h := by
  intro b o qs hqs
  obtain ⟨hb, ho, hn, hh⟩ := hr b o qs hqs
  refine ⟨hb, ho, hn, fun i => ?_⟩
  rw [← hh i]
  change (σ.heap.insert l p)[Loc.mk b i]?.isSome = true ↔ _
  by_cases he : Loc.mk b i = l
  · rw [he, _root_.Std.ExtTreeMap.getElem?_insert_self]
    exact iff_of_true rfl hl
  · rw [lookup_insert_ne he]

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_rel_init_mem]
theorem heapBlockSizeRel_initMem (b : DynBlock) (h : GMap Loc (Option Nat)) (n : Nat)
    (σ : State) (v : Val) (hn : n ≠ 0) (hnot : b ∉ σ.usedDynBlocks)
    (hnone : ∀ m : Int, σ.heap[dynLoc b +ₗ m]? = none) (hr : HeapBlockSizeRel σ h) :
    HeapBlockSizeRel
      ⟨heapArray (dynLoc b) (List.replicate n v) ∪ₘ σ.heap, {b} ∪ σ.usedDynBlocks, σ.globals⟩
      (h.insert (dynLoc b) (some n)) := by
  intro b' i' o hl
  have hd := heapArray_map_disjoint σ.heap (dynLoc b) (List.replicate n v)
    (fun i _ _ => hnone i)
  rcases lookup_insert_some.mp hl with ⟨he, rfl⟩ | ⟨_, hl⟩
  · obtain ⟨rfl, rfl⟩ := Loc.mk.inj he
    refine ⟨LawfulSet.mem_union.mpr (.inl (LawfulSet.mem_singleton.mpr rfl)),
      rfl, Nat.pos_of_ne_zero hn, fun i => ?_⟩
    dsimp
    change _ ↔ 0 ≤ i ∧ i < (n : Int)
    rw [← mk_locAdd (.dyn b) i, Option.isSome_iff_exists]
    constructor
    · rintro ⟨x, hx⟩
      rcases (lookup_union_some hd).mp hx with ha | ho
      · obtain ⟨j, w, hj, he, _, hw⟩ := (heapArray_lookup ..).mp ha
        have he' := locAdd_inj (dynLoc b) he
        rw [List.getElem?_replicate] at hw
        split at hw <;> first | contradiction | omega
      · rw [he, hnone] at ho
        contradiction
    · intro hi
      refine ⟨(.read 0, v), (lookup_union_some hd).mpr (.inl ?_)⟩
      exact (heapArray_lookup ..).mpr ⟨i, v, hi.1, rfl, rfl, List.getElem?_replicate_of_lt (by omega)⟩
  · obtain ⟨hb, hi, hpos, hrs⟩ := hr b' i' o hl
    refine ⟨?_, hi, hpos, fun i => ?_⟩
    · cases b' with
      | global => trivial
      | dyn => exact LawfulSet.mem_union.mpr (.inr hb)
    · rw [← hrs i]
      dsimp
      apply iff_of_eq
      congr 1
      apply congrArg Option.isSome
      apply Option.ext
      intro x
      rw [lookup_union_some hd, heapArray_lookup]
      refine or_iff_right ?_
      rintro ⟨_, _, _, he, _⟩
      have hblock : b' = .dyn b := congrArg Loc.block he
      subst b'
      exact hnot hb

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_rel_free_mem]
theorem heapBlockSizeRel_freeMem (σ : State) (hF : GMap Loc (Option Nat)) (n : Nat)
    (l : Loc) (hidx : l.idx = 0) (hl : hF[l]? = some (some n))
    (hr : HeapBlockSizeRel σ hF) :
    HeapBlockSizeRel (stateUpdHeap (freeMem l n) σ) (hF.insert l none) := by
  obtain ⟨b', idx⟩ := l
  change idx = 0 at hidx
  subst idx
  intro b i qs hlook
  obtain ⟨hb, _, _, hrs⟩ := hr b' 0 (some n) hl
  rcases lookup_insert_some.mp hlook with ⟨he, rfl⟩ | ⟨hne, he⟩
  · obtain ⟨rfl, rfl⟩ := Loc.mk.inj he
    refine ⟨hb, rfl, Nat.zero_lt_one, fun i => ?_⟩
    dsimp [stateUpdHeap]
    constructor
    · intro ha
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨hx, hne | hout⟩ := (lookup_freeMem_some ..).mp hx
      · exact (hne rfl).elim
      · have := (hrs i).mp (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
        simp only [Option.getD_some, Int.zero_add] at this hout
        exact (hout this).elim
    · omega
  · obtain ⟨hb, hi, hpos, hs⟩ := hr b i qs he
    refine ⟨hb, hi, hpos, fun j => ?_⟩
    rw [← hs j]
    dsimp [stateUpdHeap]
    rw [lookup_freeMem_1 _ _ _ _ (by
      intro he'
      change b' = b at he'
      exact hne (by rw [he', hi]))]

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_inj]
theorem heapBlockSize_inj (n₁ : Int) (l₁ l₂ : Loc) (n₂ : Option Nat) (σ : State)
    (hn : 0 < n₁) (hr₁ : ∀ m : Int, σ.heap[l₁ +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n₁)
    (hb : l₁.block = l₂.block) :
    ⊢ heapCtx γ σ -∗ block_size l₂ 1 n₂ -∗ ⌜n₂ = some n₁.toNat ∧ l₁ = l₂⌝ := by
  rw [heapBlockSize_eq, heapBlockSizeDef]
  iintro ⟨%hF, -, HhF, -, %hr, -⟩ ⟨%b₂, %hl, Hf⟩
  subst l₂
  ihave %hf := ghost_map_lookup $$ HhF Hf
  ipureintro
  obtain ⟨b₁, o₁⟩ := l₁
  change b₁ = b₂ at hb
  subst b₁
  obtain ⟨_, _, hpos, hr₂⟩ := hr b₂ 0 n₂ hf
  cases n₂ with
  | none =>
    have hs := (hr₁ 0).mpr ⟨Int.le_refl _, hn⟩
    rw [locAdd_zero] at hs
    have h := (hr₂ o₁).mp hs
    simp only [Option.getD_none] at h
    omega
  | some n =>
    simp only [Option.getD_some] at hr₂ hpos
    by_cases hz : o₁ = 0
    · subst o₁
      refine ⟨?_, rfl⟩
      have eq (i : Int) : (0 ≤ i ∧ i < n) ↔ (0 ≤ i ∧ i < n₁) := by
        rw [← hr₂ i, ← hr₁ i, mk_locAdd]
      congr 1
      by_cases hlt : n₁ < n
      · have := (eq n₁).mp (by omega)
        omega
      by_cases hgt : (n : Int) < n₁
      · have := (eq n).mpr (by omega)
        omega
      omega
    by_cases hneg : o₁ < 0
    · have hs := (hr₁ 0).mpr ⟨Int.le_refl _, hn⟩
      rw [locAdd_zero] at hs
      have := (hr₂ o₁).mp hs
      omega
    · have hs := (hr₂ 0).mpr (by omega)
      have he : Loc.mk b₂ o₁ +ₗ -o₁ = Loc.mk b₂ 0 := by simp [locAdd]; omega
      have := (hr₁ (-o₁)).mp (he.symm ▸ hs)
      omega

@[rocq_alias simuliris.simulang.logical_heap.heap_block_size_lookup]
theorem heapBlockSize_lookup (σ : State) (l l' : Loc) (x : LockState × Val) (n : Option Nat)
    (q : Qp) (hlo : σ.heap[l']? = some x) (hb : l'.block = l.block) :
    ⊢ heapCtx γ σ -∗ block_size l q n -∗ ⌜∃ i : Nat, i < n.getD 0 ∧ l' = l +ₗ i⌝ := by
  rw [heapBlockSize_eq, heapBlockSizeDef]
  iintro ⟨%hF, -, HhF, -, %hr, -⟩ ⟨%b, %hl, Hf⟩
  subst l
  ihave %hf := ghost_map_lookup $$ HhF Hf
  ipureintro
  obtain ⟨_, _, _, hrs⟩ := hr b 0 n hf
  have hl' : l' = Loc.mk b l'.idx := by cases l'; cases hb; rfl
  rw [hl'] at hlo
  have ho := (hrs l'.idx).mp (Option.isSome_iff_exists.mpr ⟨x, hlo⟩)
  refine ⟨l'.idx.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg ho.1, mk_locAdd]
  exact hl'

@[rocq_alias simuliris.simulang.logical_heap.heap_ctx_wf]
theorem heapCtx_wf (σ : State) : ⊢ heapCtx γ σ -∗ ⌜HeapWf σ⌝ := by
  iintro ⟨%hF, -, -, -, -, %h⟩
  ipureintro
  exact h

open BigOpL
open Iris.Std (get? LawfulPartialMap)

@[rocq_alias simuliris.simulang.logical_heap.heap_alloc_vs]
theorem heap_alloc_vs (h : SimpLang.Heap) (l : Loc) (n : Nat) (v : Val)
    (hfree : ∀ m : Int, h[l +ₗ m]? = none) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) ==∗
      iOwn (E := HeapG.heapInG) γ.heapName (● toHeap (heapArray l (List.replicate n v) ∪ₘ h)) ∗
      iOwn (E := HeapG.heapInG) γ.heapName
        (◯ ([^ op list] i ↦ w ∈ List.replicate n v,
          (singleton (l +ₗ i) ((1, .inr 0), toAgree w) : HeapUR))) := by
  rw [← iOwn_op.to_eq]
  apply entails_wand
  apply iOwn_update
  apply Auth.auth_update_alloc
  induction n generalizing l with
  | zero =>
    rw [List.replicate_zero, heapArray, union_empty_left]
    exact .id _
  | succ n ih =>
    rw [List.replicate_succ, bigOpL_consZ_left (fun i w =>
      (singleton (l +ₗ i) ((1, .inr 0), toAgree w) : HeapUR))]
    refine (ih (l +ₗ 1) (by intro m; rw [locAdd_assoc]; exact hfree _)).trans ?_
    rw [locAdd_zero]
    have ht : get? ([^ op list] i ↦ w ∈ List.replicate n v,
        (singleton (l +ₗ (1 + i)) ((1, .inr 0), toAgree w) : HeapUR)) l = none := by
      rw [bigOpL_hom (op₁ := op) (op₂ := op) (f := (get? · l)) (R := Eq), bigOpL_none]
      intro k _ _
      apply LawfulPartialMap.get?_singleton_ne
      intro he
      have := locAdd_inj l (he.trans (locAdd_zero _).symm)
      omega
    rw [← Iris.Heap.insert_eq_singleton_op_singleton ht, heapArray, singleton_union,
      insert_union, toHeap_insert, ← partialMap_insert]
    simp only [locAdd_assoc]
    apply Iris.Heap.alloc_local_update
    · apply lookup_toHeap_none
      rw [lookup_union]
      have hl : (heapArray (l +ₗ 1) (List.replicate n v))[l]? = none := by
        apply Option.not_isSome_iff_eq_none.mp
        intro hx
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hx
        obtain ⟨i, w, hi, he, _, _⟩ := (heapArray_lookup ..).mp hx
        rw [locAdd_assoc] at he
        have := locAdd_inj l (he.symm.trans (locAdd_zero _).symm)
        omega
      rw [hl]
      change h[l]? = none
      simpa only [locAdd_zero] using hfree 0
    · exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_alloc]
theorem heap_alloc (σ : State) (b : DynBlock) (n : Int) (v : Val)
    (hn : 0 < n) (hnot : b ∉ σ.usedDynBlocks) (hfree : ∀ m : Int, σ.heap[dynLoc b +ₗ m]? = none) :
    ⊢ heapCtx γ σ ==∗
      heapCtx γ ⟨heapArray (dynLoc b) (List.replicate n.toNat v) ∪ₘ σ.heap,
          {b} ∪ σ.usedDynBlocks, σ.globals⟩ ∗
      block_size (dynLoc b) 1 (some n.toNat) ∗
      dynLoc b ↦∗ List.replicate n.toNat v := by
  iintro ⟨%hF, Hval, HhF, Hg, %hr, %hwf⟩
  have hn' : n.toNat ≠ 0 := by omega
  imod heap_alloc_vs γ σ.heap (dynLoc b) n.toNat v hfree $$ Hval with ⟨Hval, Hpt⟩
  have hins : get? hF (dynLoc b) = none := by
    change hF[dynLoc b]? = none
    cases hl : hF[dynLoc b]? with
    | none => rfl
    | some o => exact (hnot (hr (.dyn b) 0 o hl).1).elim
  imod ghost_map_insert (dynLoc b) (some n.toNat) hins $$ HhF with ⟨HhF, Hblock⟩
  have hne : List.replicate n.toNat v ≠ [] := by
    intro he
    exact hn' (by simpa using congrArg List.length he)
  rw [heapBlockSize_eq, heapBlockSizeDef, (heapPointstoVec_combine γ _ _ _ hne).to_eq]
  imodintro
  iframe Hpt
  isplitr [Hblock]
  · iexists (hF.insert (dynLoc b) (some n.toNat))
    rw [partialMap_insert]
    iframe Hval HhF Hg
    isplit
    · ipureintro
      exact heapBlockSizeRel_initMem b hF _ σ v hn' hnot hfree hr
    · ipureintro
      exact heapWf_initMem _ _ _ _ hwf
  · iexists (.dyn b : Block)
    iframe Hblock
    ipureintro
    rfl

@[rocq_alias simuliris.simulang.logical_heap.heap_free_vs]
theorem heap_free_vs (h : SimpLang.Heap) (l : Loc) (vl : List Val) (sts : List LockState)
    (hlen : vl.length = sts.length) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) ∗
      iOwn (E := HeapG.heapInG) γ.heapName
        (◯ ([^ op list] i ↦ w ∈ sts.zip vl,
          (singleton (l +ₗ i) ((1, toLockStateR w.1), toAgree w.2) : HeapUR))) ==∗
      iOwn (E := HeapG.heapInG) γ.heapName (● toHeap (freeMem l vl.length h)) := by
  rw [← iOwn_op.to_eq]
  apply entails_wand
  apply iOwn_update
  apply Auth.auth_update_dealloc
  induction vl generalizing h l sts with
  | nil =>
    cases sts with
    | nil => exact .id _
    | cons => contradiction
  | cons v vl ih =>
    cases sts with
    | nil => contradiction
    | cons st sts =>
      have hlen' := Nat.succ.inj hlen
      rw [List.zip_cons_cons, bigOpL_consZ_left (fun i (w : LockState × Val) =>
        (singleton (l +ₗ i) ((1, toLockStateR w.1), toAgree w.2) : HeapUR)), locAdd_zero]
      apply LocalUpdate.total_valid
      intro _ hv _
      have ht : get? ([^ op list] i ↦ w ∈ sts.zip vl,
          (singleton (l +ₗ (1 + i)) ((1, toLockStateR w.1), toAgree w.2) : HeapUR)) l = none := by
        specialize hv l
        rw [Iris.Heap.get?_op, LawfulPartialMap.get?_singleton_eq rfl] at hv
        exact Option.exclusiveN_some_left ((valid_iff_validN' 0).mp hv)
      rw [← Iris.Heap.insert_eq_singleton_op_singleton ht]
      refine (Iris.Heap.delete_local_update (i := l) ((1, toLockStateR st), toAgree v)
        (LawfulPartialMap.get?_insert_eq rfl)).trans ?_
      rw [LawfulPartialMap.delete_insert_cancel ht, partialMap_delete, ← toHeap_delete,
        List.length_cons, freeMem, delete_freeMem _ _ _ _ (by decide)]
      simp only [← locAdd_assoc]
      exact ih _ _ _ hlen'

@[rocq_alias simuliris.simulang.logical_heap.heap_free]
theorem heap_free (σ : State) (l : Loc) (vl : List Val) (n : Int) (sts : List LockState)
    (hn : n = vl.length) (_hd : blockIsDyn l.block) :
    ⊢ heapCtx γ σ -∗ l ↦∗[sts] vl -∗ block_size l 1 (some vl.length) ==∗
      ⌜0 < n⌝ ∗ ⌜∀ m : Int, σ.heap[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n⌝ ∗
      block_size l 1 none ∗ heapCtx γ (stateUpdHeap (freeMem l n.toNat) σ) := by
  iintro ⟨%hF, Hval, HhF, Hg, %hr, %hwf⟩
  subst n
  rw [heapBlockSize_eq]
  unfold heapBlockSizeDef
  iintro Hmt ⟨%b, %hl, Hf⟩
  subst l
  ihave %hf := ghost_map_lookup $$ HhF Hf
  obtain ⟨_, _, hpos, hdom⟩ := hr b 0 (some vl.length) hf
  simp only [Option.getD_some] at hpos hdom
  isplitr
  · imodintro
    ipureintro
    omega
  isplitr
  · imodintro
    ipureintro
    intro m
    rw [mk_locAdd]
    exact hdom m
  ihave %hlen := heapPointstoVecSt_length γ _ _ _ _ $$ Hmt
  have hne : vl ≠ [] := List.ne_nil_of_length_pos hpos
  imod heap_free_vs γ σ.heap (Loc.mk b 0) vl sts hlen.symm $$ [Hmt Hval] with Hval
  · rw [(heapPointstoVecSt_combine γ _ _ _ _ hne hlen).to_eq]
    iframe Hval Hmt
  rw [Int.toNat_natCast]
  imod ghost_map_update none $$ HhF Hf with ⟨HhF, Hf⟩
  imodintro
  isplitl [Hf]
  · iexists b
    iframe Hf
    ipureintro
    rfl
  iexists (hF.insert (Loc.mk b 0) none)
  rw [partialMap_insert]
  dsimp only [stateUpdHeap]
  iframe Hval HhF Hg
  isplit
  · ipureintro
    exact heapBlockSizeRel_freeMem σ hF vl.length _ rfl hf hr
  · ipureintro
    exact heapWf_freeMem _ _ _ hwf

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_lookup]
theorem heapPointsto_lookup (h : SimpLang.Heap) (l : Loc) (ls : LockState) (q : Qp) (v : Val) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) -∗
      iOwn (E := HeapG.heapInG) γ.heapName
        (◯ (singleton l ((q, toLockStateR ls), toAgree v) : HeapUR)) -∗
      ⌜∃ n' : Nat, h[l]? = some ((match ls with
        | .read n => LockState.read (n + n')
        | .write => LockState.write), v)⌝ := by
  iintro Hauth Hfrag
  icombine Hauth Hfrag gives %hv
  obtain ⟨hi, _⟩ := Auth.auth_both_valid_discrete.mp hv
  ipureintro
  obtain ⟨y, hl, hinc⟩ := Iris.Heap.singleton_inc_iff.mp hi
  rw [toHeap, LawfulPartialMap.get?_map] at hl
  obtain ⟨⟨ls', v'⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨hp, ha⟩ := Option.some_mk_inc_total_snd hinc
  have he : v = v' := Agree.toAgree_included.mp ha
  subst v'
  obtain ⟨_, hls⟩ := Option.some_mk_inc hp
  change h[l]? = some (ls', v) at hget
  rw [hget]
  cases ls <;> cases ls' <;>
    obtain ⟨_ | (_ | n' | _), he⟩ := Option.some_inc_some_iff_opM.mp hls <;>
    cases he
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨_, rfl⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_pointsto_lookup_1]
theorem heapPointsto_lookup_1 (h : SimpLang.Heap) (l : Loc) (ls : LockState) (v : Val) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) -∗
      iOwn (E := HeapG.heapInG) γ.heapName
        (◯ (singleton l ((1, toLockStateR ls), toAgree v) : HeapUR)) -∗
      ⌜h[l]? = some (ls, v)⌝ := by
  iintro Hauth Hfrag
  icombine Hauth Hfrag gives %hv
  obtain ⟨hi, _⟩ := Auth.auth_both_valid_discrete.mp hv
  ipureintro
  obtain ⟨y, hl, hinc⟩ := Iris.Heap.singleton_inc_iff.mp hi
  rw [toHeap, LawfulPartialMap.get?_map] at hl
  obtain ⟨⟨ls', v'⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
  have he := Option.eqv_of_inc_exclusive hinc (by
    cases ls' <;> exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩)
  obtain ⟨hp, ha⟩ := Prod.mk.inj he
  have he : v = v' := Agree.toAgree_inj ha
  subst v'
  have he : ls = ls' := by
    have hls : toLockStateR ls = toLockStateR ls' := (Prod.mk.inj hp).2
    cases ls <;> cases ls' <;> cases hls <;> rfl
  subst ls'
  exact hget

@[rocq_alias simuliris.simulang.logical_heap.heap_read_vs]
theorem heap_read_vs (h : SimpLang.Heap) (n₁ n₂ nf : Nat) (l : Loc) (q : Qp) (v : Val)
    (hl : h[l]? = some (.read (n₁ + nf), v)) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) -∗ l ↦[.read n₁]{q} v ==∗
      iOwn (E := HeapG.heapInG) γ.heapName (● toHeap (h.insert l (.read (n₂ + nf), v))) ∗
      l ↦[.read n₂]{q} v := by
  rw [heapPointsto_eq]
  unfold heapPointstoDef
  apply entails_wand
  apply wand_intro
  rw [← iOwn_op.to_eq, ← iOwn_op.to_eq, toHeap_insert, ← partialMap_insert]
  apply iOwn_update
  apply Auth.auth_update
  apply Iris.Heap.singleton_local_update (x := ((1, toLockStateR (.read (n₁ + nf))), toAgree v))
  · rw [toHeap, LawfulPartialMap.get?_map]
    change h[l]?.map _ = _
    rw [hl]
    rfl
  apply LocalUpdate.prod_1
  apply LocalUpdate.prod_2
  apply Csum.local_update_r
  letI : LeftCancelAdd Nat := ⟨fun h => Nat.add_left_cancel h⟩
  apply CommMonoidLike.leftCancelAdd_local_update
  change n₁ + nf + n₂ = n₂ + nf + n₁
  omega

@[rocq_alias simuliris.simulang.logical_heap.heap_read_st]
theorem heap_read_st (σ : State) (l : Loc) (st : LockState) (q : Qp) (v : Val) :
    ⊢ heapCtx γ σ -∗ l ↦[st]{q} v -∗
      ⌜∃ n' : Nat, σ.heap[l]? = some ((match st with
        | .read n => LockState.read (n + n')
        | .write => LockState.write), v)⌝ := by
  rw [heapPointsto_eq, heapPointstoDef]
  iintro ⟨%hF, Hσ, -, -⟩ Hmt
  iapply heapPointsto_lookup γ σ.heap l st q v $$ Hσ Hmt

@[rocq_alias simuliris.simulang.logical_heap.heap_read_st_1]
theorem heap_read_st_1 (σ : State) (l : Loc) (st : LockState) (v : Val) :
    ⊢ heapCtx γ σ -∗ l ↦[st] v -∗ ⌜σ.heap[l]? = some (st, v)⌝ := by
  rw [heapPointsto_eq, heapPointstoDef]
  iintro ⟨%hF, Hσ, -, -⟩ Hmt
  iapply heapPointsto_lookup_1 γ σ.heap l st v $$ Hσ Hmt

@[rocq_alias simuliris.simulang.logical_heap.heap_read]
theorem heap_read (σ : State) (l : Loc) (q : Qp) (v : Val) :
    ⊢ heapCtx γ σ -∗ l ↦{q} v -∗ ∃ n, ⌜σ.heap[l]? = some (.read n, v)⌝ := by
  rw [heapPointsto_eq, heapPointstoDef]
  iintro ⟨%hF, Hσ, -, -⟩ Hmt
  ihave %hl := heapPointsto_lookup γ σ.heap l (.read 0) q v $$ Hσ Hmt
  obtain ⟨n, hn⟩ := hl
  iexists (0 + n)
  ipureintro
  exact hn

@[rocq_alias simuliris.simulang.logical_heap.heap_read_1]
theorem heap_read_1 (σ : State) (l : Loc) (v : Val) :
    ⊢ heapCtx γ σ -∗ l ↦ v -∗ ⌜σ.heap[l]? = some (.read 0, v)⌝ := by
  rw [heapPointsto_eq, heapPointstoDef]
  iintro ⟨%hF, Hσ, -, -⟩ Hmt
  iapply heapPointsto_lookup_1 γ σ.heap l (.read 0) v $$ Hσ Hmt

@[rocq_alias simuliris.simulang.logical_heap.heap_read_na_1]
theorem heap_read_na_1 (l : Loc) (q : Qp) (v : Val) (n : Nat) (σ : State) :
    ⊢ heapCtx γ σ -∗ l ↦[.read n]{q} v ==∗ ∃ n',
      ⌜σ.heap[l]? = some (.read (n + n'), v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.read (n + n' + 1), v)) σ) ∗
      l ↦[.read (n + 1)]{q} v := by
  iintro Hσ Hmt
  ihave %hs := heap_read_st γ σ l (.read n) q v $$ Hσ Hmt
  obtain ⟨n', hl⟩ := hs
  change σ.heap[l]? = some (.read (n + n'), v) at hl
  icases Hσ with ⟨%hF, Hσ, HhF, Hg, %hr, %hwf⟩
  imod heap_read_vs γ σ.heap n (n + 1) n' l q v hl $$ Hσ Hmt with ⟨Hσ, Hmt⟩
  rw [Nat.succ_add]
  imodintro
  iexists n'
  isplitr
  · ipureintro
    exact hl
  iframe Hmt
  iexists hF
  dsimp only [stateUpdHeap]
  iframe Hσ HhF Hg
  have his : σ.heap[l]?.isSome := Option.isSome_iff_exists.mpr ⟨_, hl⟩
  isplit
  · ipureintro
    exact heapBlockSizeRel_stable σ hF l _ hr his
  · ipureintro
    exact heapWf_insert σ l _ hwf his

@[rocq_alias simuliris.simulang.logical_heap.heap_read_na_2]
theorem heap_read_na_2 (σ : State) (l : Loc) (q : Qp) (v : Val) (n : Nat) :
    ⊢ heapCtx γ σ -∗ l ↦[.read (n + 1)]{q} v ==∗ ∃ n',
      ⌜σ.heap[l]? = some (.read (n + n' + 1), v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.read (n + n'), v)) σ) ∗
      l ↦[.read n]{q} v := by
  iintro Hσ Hmt
  ihave %hs := heap_read_st γ σ l (.read (n + 1)) q v $$ Hσ Hmt
  obtain ⟨n', hl⟩ := hs
  change σ.heap[l]? = some (.read (n + 1 + n'), v) at hl
  icases Hσ with ⟨%hF, Hσ, HhF, Hg, %hr, %hwf⟩
  imod heap_read_vs γ σ.heap (n + 1) n n' l q v hl $$ Hσ Hmt with ⟨Hσ, Hmt⟩
  imodintro
  iexists n'
  isplitr
  · ipureintro
    simpa only [Nat.succ_add] using hl
  iframe Hmt
  iexists hF
  dsimp only [stateUpdHeap]
  iframe Hσ HhF Hg
  have his : σ.heap[l]?.isSome := Option.isSome_iff_exists.mpr ⟨_, hl⟩
  isplit
  · ipureintro
    exact heapBlockSizeRel_stable σ hF l _ hr his
  · ipureintro
    exact heapWf_insert σ l _ hwf his

@[rocq_alias simuliris.simulang.logical_heap.heap_read_na]
theorem heap_read_na (σ : State) (l : Loc) (q : Qp) (v : Val) :
    ⊢ heapCtx γ σ -∗ l ↦{q} v ==∗ ∃ n,
      ⌜σ.heap[l]? = some (.read n, v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.read (n + 1), v)) σ) ∗
      ∀ σ₂, heapCtx γ σ₂ ==∗ ∃ n₂, ⌜σ₂.heap[l]? = some (.read (n₂ + 1), v)⌝ ∗
        heapCtx γ (stateUpdHeap (·.insert l (.read n₂, v)) σ₂) ∗ l ↦{q} v := by
  iintro Hσ Hmt
  imod heap_read_na_1 γ l q v 0 σ $$ Hσ Hmt with ⟨%n, %hl, Hσ, Hmt⟩
  imodintro
  iexists (0 + n)
  iframe Hσ
  isplitr
  · ipureintro
    exact hl
  iintro %σ₂ Hσ
  imod heap_read_na_2 γ σ₂ l q v 0 $$ Hσ Hmt with ⟨%n₂, %hl₂, Hσ, Hmt⟩
  imodintro
  iexists (0 + n₂)
  iframe Hσ Hmt
  ipureintro
  exact hl₂

@[rocq_alias simuliris.simulang.logical_heap.heap_write_vs]
theorem heap_write_vs (h : SimpLang.Heap) (st₁ st₂ : LockState) (l : Loc) (v v' : Val)
    (hl : h[l]? = some (st₁, v)) :
    ⊢ iOwn (E := HeapG.heapInG) γ.heapName (● toHeap h) -∗ l ↦[st₁] v ==∗
      iOwn (E := HeapG.heapInG) γ.heapName (● toHeap (h.insert l (st₂, v'))) ∗ l ↦[st₂] v' := by
  rw [heapPointsto_eq]
  unfold heapPointstoDef
  apply entails_wand
  apply wand_intro
  rw [← iOwn_op.to_eq, ← iOwn_op.to_eq, toHeap_insert, ← partialMap_insert]
  apply iOwn_update
  apply Auth.auth_update
  apply Iris.Heap.singleton_local_update (x := ((1, toLockStateR st₁), toAgree v))
  · rw [toHeap, LawfulPartialMap.get?_map]
    change h[l]?.map _ = _
    rw [hl]
    rfl
  apply LocalUpdate.exclusive
  cases st₂ <;> exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩

@[rocq_alias simuliris.simulang.logical_heap.heap_write]
theorem heap_write (σ : State) (l : Loc) (v v' : Val) (st st' : LockState) :
    ⊢ heapCtx γ σ -∗ l ↦[st] v ==∗
      heapCtx γ (stateUpdHeap (·.insert l (st', v')) σ) ∗ l ↦[st'] v' := by
  iintro Hσ Hmt
  ihave %hl := heap_read_st_1 γ σ l st v $$ Hσ Hmt
  icases Hσ with ⟨%hF, Hσ, HhF, Hg, %hr, %hwf⟩
  imod heap_write_vs γ σ.heap st st' l v v' hl $$ Hσ Hmt with ⟨Hσ, Hmt⟩
  imodintro
  iframe Hmt
  iexists hF
  dsimp only [stateUpdHeap]
  iframe Hσ HhF Hg
  have his : σ.heap[l]?.isSome := Option.isSome_iff_exists.mpr ⟨_, hl⟩
  isplit
  · ipureintro
    exact heapBlockSizeRel_stable σ hF l _ hr his
  · ipureintro
    exact heapWf_insert σ l _ hwf his

@[rocq_alias simuliris.simulang.logical_heap.heap_write_na_1]
theorem heap_write_na_1 (σ : State) (l : Loc) (v : Val) (st : LockState) :
    ⊢ heapCtx γ σ -∗ l ↦[st] v ==∗
      ⌜σ.heap[l]? = some (st, v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.write, v)) σ) ∗ l ↦[.write] v := by
  iintro Hσ Hmt
  ihave %hl := heap_read_st_1 γ σ l st v $$ Hσ Hmt
  isplitr
  · imodintro
    ipureintro
    exact hl
  iapply heap_write γ σ l v v st .write $$ Hσ Hmt

@[rocq_alias simuliris.simulang.logical_heap.heap_write_na_2]
theorem heap_write_na_2 (σ : State) (l : Loc) (v v' : Val) :
    ⊢ heapCtx γ σ -∗ l ↦[.write] v ==∗
      ⌜σ.heap[l]? = some (.write, v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.read 0, v')) σ) ∗ l ↦ v' := by
  iintro Hσ Hmt
  ihave %hl := heap_read_st_1 γ σ l .write v $$ Hσ Hmt
  isplitr
  · imodintro
    ipureintro
    exact hl
  iapply heap_write γ σ l v v' .write (.read 0) $$ Hσ Hmt

@[rocq_alias simuliris.simulang.logical_heap.heap_write_na]
theorem heap_write_na (σ : State) (l : Loc) (v v' : Val) :
    ⊢ heapCtx γ σ -∗ l ↦ v ==∗
      ⌜σ.heap[l]? = some (.read 0, v)⌝ ∗
      heapCtx γ (stateUpdHeap (·.insert l (.write, v)) σ) ∗
      ∀ σ₂, heapCtx γ σ₂ ==∗ ⌜σ₂.heap[l]? = some (.write, v)⌝ ∗
        heapCtx γ (stateUpdHeap (·.insert l (.read 0, v')) σ₂) ∗ l ↦ v' := by
  iintro Hσ Hmt
  imod heap_write_na_1 γ σ l v (.read 0) $$ Hσ Hmt with ⟨%hl, Hσ, Hmt⟩
  imodintro
  iframe Hσ
  isplitr
  · ipureintro
    exact hl
  iintro %σ₂ Hσ
  imod heap_write_na_2 γ σ₂ l v v' $$ Hσ Hmt with ⟨%hl₂, Hσ, Hmt⟩
  imodintro
  iframe Hσ Hmt
  ipureintro
  exact hl₂

end Heap

open GMap BigSepM
open Iris.Std (get?)

@[rocq_alias simuliris.simulang.logical_heap.heap_init]
theorem heap_init {GF : BundledGFunctors} [HeapG GF] (gs : GMap Ident Val) :
    ⊢ |==> ∃ γ : HeapNames, heapCtx γ (stateInit gs) ∗
      heapGlobals γ (dom gs) ∗
      [∗map] n ↦ v ∈ gs, heapPointsto γ (globalLoc n) (.read 0) 1 v ∗
        heapBlockSize γ (globalLoc n) 1 (some 1) := by
  let σ := stateInit gs
  imod iOwn_alloc (E := HeapG.heapInG) ((● toHeap σ.heap) • (◯ toHeap σ.heap))
    (Auth.auth_both_valid_discrete.mpr ⟨.rfl, toHeap_valid _⟩) with ⟨%γheap, Hheap, Hfrag⟩
  imod ghost_map_alloc (kmap globalLoc (fmap (fun _ => some (1 : Nat)) gs))
    with ⟨%γfmap, Hfmap, Hffrag⟩
  imod iOwn_alloc (E := HeapG.heapGlobalsInG) (toAgree (DiscreteO.mk (dom gs)))
    Agree.toAgree_valid with ⟨%γg, #Hg⟩
  iexists (HeapNames.mk γheap γfmap γg)
  imodintro
  dsimp only [heapCtx, σ, stateInit]
  rw [heapGlobals_eq]
  dsimp only [heapGlobalsDef]
  iframe Hg
  iclear Hg
  isplitr [Hfrag Hffrag]
  · iexists (kmap globalLoc (fmap (fun _ => some (1 : Nat)) gs))
    iframe Hheap Hfmap
    isplit
    · ipureintro
      intro b i o hl
      obtain ⟨g, he, hlook⟩ := (lookup_kmap_some globalLoc_inj).mp hl
      obtain ⟨rfl, rfl⟩ := Loc.mk.inj he
      rw [lookup_fmap] at hlook
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hlook
      refine ⟨trivial, rfl, Nat.zero_lt_one, fun j => ?_⟩
      dsimp only [Option.getD_some, stateInit]
      rw [Option.isSome_iff_exists]
      by_cases hz : j = 0
      · subst j
        refine iff_of_true ⟨(.read 0, v), (lookup_kmap_some globalLoc_inj).mpr ?_⟩ (by omega)
        exact ⟨g, rfl, by rw [_root_.Std.ExtTreeMap.getElem?_map, hv]; rfl⟩
      · constructor
        · rintro ⟨x, hx⟩
          obtain ⟨_, he', _⟩ := (lookup_kmap_some globalLoc_inj).mp hx
          exact (hz (Loc.mk.inj he').2.symm).elim
        · omega
    · ipureintro
      exact stateInit_wf gs
  rw [heapPointsto_eq, heapBlockSize_eq]
  dsimp only [heapPointstoDef, heapBlockSizeDef]
  rw [map_eq_fmap (fun v => (LockState.read 0, v)) gs]
  clear σ
  iinduction gs using GMap.inductionOn with
  | empty =>
    iapply bigSepM_empty.mpr
    itrivial
  | insert k v gs hk ih =>
    have hk' : get? gs k = none := hk
    have hsz : get? (kmap globalLoc (fmap (fun _ => some (1 : Nat)) gs))
        (globalLoc k) = none := by
      apply (lookup_kmap_none globalLoc_inj).mpr
      intro j he
      rw [globalLoc_inj he, lookup_fmap, hk]
      rfl
    have hheap : get? (toHeap (kmap globalLoc (fmap (fun x => (LockState.read 0, x)) gs)))
        (globalLoc k) = none := by
      apply lookup_toHeap_none
      apply (lookup_kmap_none globalLoc_inj).mpr
      intro j he
      rw [globalLoc_inj he, lookup_fmap, hk]
      rfl
    rw [fmap_insert, fmap_insert, kmap_insert globalLoc_inj, kmap_insert globalLoc_inj,
      toHeap_insert, ← partialMap_insert, ← partialMap_insert, ← partialMap_insert,
      (bigSepM_insert hk').to_eq, (bigSepM_insert hsz).to_eq,
      Iris.Heap.insert_eq_singleton_op_singleton hheap, Auth.frag_op, iOwn_op.to_eq]
    icases Hffrag with ⟨Hf, Hffrag⟩
    icases Hfrag with ⟨Hp, Hfrag⟩
    isplitl [Hf Hp]
    · iframe Hp
      iexists (Block.global k)
      iframe Hf
      ipureintro
      rfl
    · iapply ih $$ Hfrag Hffrag

end Simuliris.SimuLang
