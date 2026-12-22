/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/primitive_laws.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.GhostMap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.LogicalHeap

/-! The SimuLang state interpretation, its invariant interface, and the basic
rules for operations supported by that invariant. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang GMap Stdpp Iris Iris.BI BigSepM
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.primitive_laws.sheapGS]
class SHeapGS (GF : BundledGFunctors) where
  sheapG_genProgG : GenSimProgGS Ident Func Func GF
  sheapG_heapG : HeapG GF
  sheapG_heapTarget : HeapNames
  sheapG_heapSource : HeapNames

attribute [rocq_alias simuliris.simulang.primitive_laws.SHeapGS] SHeapGS.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheapG_gen_progG] SHeapGS.sheapG_genProgG
attribute [rocq_alias simuliris.simulang.primitive_laws.sheapG_heapG] SHeapGS.sheapG_heapG
attribute [rocq_alias simuliris.simulang.primitive_laws.sheapG_heap_target] SHeapGS.sheapG_heapTarget
attribute [rocq_alias simuliris.simulang.primitive_laws.sheapG_heap_source] SHeapGS.sheapG_heapSource
attribute [reducible, instance 1100] SHeapGS.sheapG_genProgG SHeapGS.sheapG_heapG
export SHeapGS (sheapG_genProgG sheapG_heapG sheapG_heapTarget sheapG_heapSource)

@[rocq_alias simuliris.simulang.primitive_laws.sheapGpreS]
class SHeapGpreS (GF : BundledGFunctors) where
  sbijPreHeapG : HeapG GF
  sbijPreProgG : GenProgGpreS GF Ident Func

attribute [rocq_alias simuliris.simulang.primitive_laws.SHeapGpreS] SHeapGpreS.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sbij_pre_heapG] SHeapGpreS.sbijPreHeapG
attribute [rocq_alias simuliris.simulang.primitive_laws.sbij_pre_progG] SHeapGpreS.sbijPreProgG
attribute [reducible, instance 1000] SHeapGpreS.sbijPreHeapG SHeapGpreS.sbijPreProgG

-- Rocq priority 1 wins over 10. With both classes in scope its search
-- recovers the program pre-class through the named target projection.
-- Lean needs the intermediate name to be determined by the instance head.
instance (priority := 1100) SHeapGS.progPreTarget {GF : BundledGFunctors} [gs : SHeapGS GF] :
    GenProgGpreS GF Ident Func :=
  gs.sheapG_genProgG.genProgInGTarget.genProgPreNameG

@[rocq_alias simuliris.simulang.primitive_laws.«sheapΣ»]
def sheapSig := heapSig ++ genProgSig Ident Func

@[instance, rocq_alias simuliris.simulang.primitive_laws.«subG_sheapΣ»]
opaque subG_sheapSig (GF : BundledGFunctors) [h : SubG sheapSig GF] : SHeapGpreS GF := {
  sbijPreHeapG := @subG_heapSig _ h.left
  sbijPreProgG := @subG_genProgSig GF Ident Func _ _ _ _ _ h.right
}

@[rocq_alias simuliris.simulang.primitive_laws.sheapInv]
class SHeapInv (GF : BundledGFunctors) where
  sheapInv : SimpLang.Prog → State → List Expr → IProp GF
  sheapInv_pure_prim_step (Pₛ : SimpLang.Prog) (σₛ : State) (eₛ : Expr)
      (T : List Expr) (π : ThreadId) (eₛ' : Expr) :
    T[π]? = some eₛ →
    (∀ σₛ' : State, σₛ'.globals = σₛ.globals → PrimStep (Λ := simpLang) Pₛ eₛ σₛ' eₛ' σₛ' []) →
    sheapInv Pₛ σₛ T ⊢ sheapInv Pₛ σₛ (T.set π eₛ')
  sheapExtRel : ThreadId → Val → Val → IProp GF

attribute [rocq_alias simuliris.simulang.primitive_laws.SHeapRel] SHeapInv.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv] SHeapInv.sheapInv
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_pure_prim_step] SHeapInv.sheapInv_pure_prim_step
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_ext_rel] SHeapInv.sheapExtRel
export SHeapInv (sheapInv sheapInv_pure_prim_step sheapExtRel)

section Supports
variable {GF : BundledGFunctors} [s : SHeapInv GF]

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvSupportsLoad]
class SHeapInvSupportsLoad (o : Order) : Prop where
  sheapInv_load (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr) (lₛ : Loc)
      (v : Val) (n : Nat) (Kₛ : Ectx) (π : ThreadId) :
    Tₛ[π]? = some (fill Kₛ (.load o sl(#lₛ))) →
    σₛ.heap[lₛ]? = some (.read n, v) →
    o ≠ .na2 →
    PoolSafe (Λ := simpLang) Pₛ Tₛ σₛ →
    HeapWf σₛ →
    s.sheapInv Pₛ σₛ Tₛ ⊢ s.sheapInv Pₛ σₛ (Tₛ.set π (fill Kₛ (.val v)))

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvSupportsLoad] SHeapInvSupportsLoad.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_load] SHeapInvSupportsLoad.sheapInv_load

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvSupportsStore]
class SHeapInvSupportsStore (o : Order) : Prop where
  sheapInv_store (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr) (lₛ : Loc)
      (v v' : Val) (Kₛ : Ectx) (π : ThreadId) :
    σₛ.heap[lₛ]? = some (.read 0, v) →
    Tₛ[π]? = some (fill Kₛ (.store o sl(#lₛ) (.val v'))) →
    PoolSafe (Λ := simpLang) Pₛ Tₛ σₛ →
    HeapWf σₛ →
    s.sheapInv Pₛ σₛ Tₛ ⊢
      s.sheapInv Pₛ (stateUpdHeap (·.insert lₛ (.read 0, v')) σₛ) (Tₛ.set π (fill Kₛ sl(#())))

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvSupportsStore] SHeapInvSupportsStore.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_store] SHeapInvSupportsStore.sheapInv_store

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvSupportsAlloc]
class SHeapInvSupportsAlloc : Prop where
  sheapInv_alloc (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr)
      (n : Int) (v : Val) (Kₛ : Ectx) (π : ThreadId) :
    0 < n →
    Tₛ[π]? = some (fill Kₛ (.allocN sl(#n) (.val v))) →
    PoolSafe (Λ := simpLang) Pₛ Tₛ σₛ →
    HeapWf σₛ →
    s.sheapInv Pₛ σₛ Tₛ ⊢
      s.sheapInv Pₛ
        ⟨heapArray (dynLoc (fresh σₛ.usedDynBlocks)) (List.replicate n.toNat v) ∪ₘ σₛ.heap,
          {fresh σₛ.usedDynBlocks} ∪ σₛ.usedDynBlocks, σₛ.globals⟩
        (Tₛ.set π (fill Kₛ sl(#(dynLoc (fresh σₛ.usedDynBlocks)))))

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvSupportsAlloc] SHeapInvSupportsAlloc.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_alloc] SHeapInvSupportsAlloc.sheapInv_alloc

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvSupportsFree]
class SHeapInvSupportsFree : Prop where
  sheapInv_free (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr)
      (n : Int) (l : Loc) (Kₛ : Ectx) (π : ThreadId) :
    0 < n →
    Tₛ[π]? = some (fill Kₛ (.freeN sl(#n) sl(#l))) →
    PoolSafe (Λ := simpLang) Pₛ Tₛ σₛ →
    HeapWf σₛ →
    s.sheapInv Pₛ σₛ Tₛ ⊢
      s.sheapInv Pₛ (stateUpdHeap (freeMem l n.toNat) σₛ) (Tₛ.set π (fill Kₛ sl(#())))

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvSupportsFree] SHeapInvSupportsFree.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_free] SHeapInvSupportsFree.sheapInv_free

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvSupportsFork]
class SHeapInvSupportsFork : Prop where
  sheapInv_fork (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr)
      (Kₛ : Ectx) (π : ThreadId) (eₛ : Expr) :
    Tₛ[π]? = some (fill Kₛ (.fork eₛ)) →
    PoolSafe (Λ := simpLang) Pₛ Tₛ σₛ →
    HeapWf σₛ →
    s.sheapInv Pₛ σₛ Tₛ ⊢ s.sheapInv Pₛ σₛ (Tₛ.set π (fill Kₛ sl(#())) ++ [eₛ])

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvSupportsFork] SHeapInvSupportsFork.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_fork] SHeapInvSupportsFork.sheapInv_fork

@[rocq_alias simuliris.simulang.primitive_laws.sheapInvStateIndependent]
class SHeapInvStateIndependent : Prop where
  sheapInv_state_independent (P₁ : SimpLang.Prog) (σ₁ : State) (T₁ : List Expr)
      (P₂ : SimpLang.Prog) (σ₂ : State) (T₂ : List Expr) :
    s.sheapInv P₁ σ₁ T₁ ⊢ s.sheapInv P₂ σ₂ T₂

attribute [rocq_alias simuliris.simulang.primitive_laws.Build_sheapInvStateIndependent] SHeapInvStateIndependent.mk
attribute [rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent] SHeapInvStateIndependent.sheapInv_state_independent

export SHeapInvSupportsLoad (sheapInv_load)
export SHeapInvSupportsStore (sheapInv_store)
export SHeapInvSupportsAlloc (sheapInv_alloc)
export SHeapInvSupportsFree (sheapInv_free)
export SHeapInvSupportsFork (sheapInv_fork)
export SHeapInvStateIndependent (sheapInv_state_independent)

variable [SHeapInvStateIndependent (GF := GF)]

@[rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent_supports_load]
instance sheapInv_state_independent_supports_load (o : Order) :
    SHeapInvSupportsLoad (GF := GF) o where
  sheapInv_load _ _ _ _ _ _ _ _ _ _ _ _ _ := sheapInv_state_independent _ _ _ _ _ _

@[rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent_supports_store]
instance sheapInv_state_independent_supports_store (o : Order) :
    SHeapInvSupportsStore (GF := GF) o where
  sheapInv_store _ _ _ _ _ _ _ _ _ _ _ _ := sheapInv_state_independent _ _ _ _ _ _

@[rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent_supports_alloc]
instance sheapInv_state_independent_supports_alloc :
    SHeapInvSupportsAlloc (GF := GF) where
  sheapInv_alloc _ _ _ _ _ _ _ _ _ _ _ := sheapInv_state_independent _ _ _ _ _ _

@[rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent_supports_free]
instance sheapInv_state_independent_supports_free :
    SHeapInvSupportsFree (GF := GF) where
  sheapInv_free _ _ _ _ _ _ _ _ _ _ _ := sheapInv_state_independent _ _ _ _ _ _

@[rocq_alias simuliris.simulang.primitive_laws.sheap_inv_state_independent_supports_fork]
instance sheapInv_state_independent_supports_fork :
    SHeapInvSupportsFork (GF := GF) where
  sheapInv_fork _ _ _ _ _ _ _ _ _ := sheapInv_state_independent _ _ _ _ _ _

end Supports

@[rocq_alias simuliris.simulang.primitive_laws.sheapGS_simulirisGS]
instance sheapGS_simulirisGS {GF : BundledGFunctors} [gs : SHeapGS GF] [s : SHeapInv GF] :
    SimulirisGS (IProp GF) simpLang where
  stateInterp Pₜ σₜ Pₛ σₛ Tₛ := iprop(
    hasProg (hG := gs.sheapG_genProgG.genProgInGTarget) Pₜ ∗
    hasProg (hG := gs.sheapG_genProgG.genProgInGSource) Pₛ ∗
    heapCtx gs.sheapG_heapTarget σₜ ∗
    heapCtx gs.sheapG_heapSource σₛ ∗
    s.sheapInv Pₛ σₛ Tₛ)
  extRel := s.sheapExtRel
  stateInterp_pure_prim_step Pₜ σₜ Pₛ σₛ eₛ T π eₛ' hT hstep := by
    iintro ⟨HPt, HPs, Ht, Hs, Hi⟩
    iframe HPt HPs Ht Hs
    iapply sheapInv_pure_prim_step Pₛ σₛ eₛ T π eₛ' hT (fun σ _ => hstep σ) $$ Hi

section Notation
variable {GF : BundledGFunctors} [gs : SHeapGS GF] [HeapG GF]

abbrev targetPointsto := heapPointsto (GF := GF) gs.sheapG_heapTarget

abbrev sourcePointsto := heapPointsto (GF := GF) gs.sheapG_heapSource

abbrev targetPointstoVecSt := heapPointstoVecSt (GF := GF) gs.sheapG_heapTarget

abbrev sourcePointstoVecSt := heapPointstoVecSt (GF := GF) gs.sheapG_heapSource

abbrev targetPointstoVec := heapPointstoVec (GF := GF) gs.sheapG_heapTarget

abbrev sourcePointstoVec := heapPointstoVec (GF := GF) gs.sheapG_heapSource

scoped notation:50 l:51 " ↦t[" st "]{" q "} " v:51 =>
  targetPointsto l st q v
scoped notation:50 l:51 " ↦t[" st "] " v:51 =>
  targetPointsto l st 1 v
scoped notation:50 l:51 " ↦t{" q "} " v:51 =>
  targetPointsto l (LockState.read 0) q v
scoped notation:50 l:51 " ↦t " v:51 =>
  targetPointsto l (LockState.read 0) 1 v

scoped notation:50 l:51 " ↦s[" st "]{" q "} " v:51 =>
  sourcePointsto l st q v
scoped notation:50 l:51 " ↦s[" st "] " v:51 =>
  sourcePointsto l st 1 v
scoped notation:50 l:51 " ↦s{" q "} " v:51 =>
  sourcePointsto l (LockState.read 0) q v
scoped notation:50 l:51 " ↦s " v:51 =>
  sourcePointsto l (LockState.read 0) 1 v

scoped notation:50 l:51 " ↦t∗[" st "]{" q "} " v:51 =>
  targetPointstoVecSt l st q v
scoped notation:50 l:51 " ↦t∗[" st "] " v:51 =>
  targetPointstoVecSt l st 1 v
scoped notation:50 l:51 " ↦t∗{" q "} " v:51 =>
  targetPointstoVec l q v
scoped notation:50 l:51 " ↦t∗ " v:51 =>
  targetPointstoVec l 1 v

scoped notation:50 l:51 " ↦s∗[" st "]{" q "} " v:51 =>
  sourcePointstoVecSt l st q v
scoped notation:50 l:51 " ↦s∗[" st "] " v:51 =>
  sourcePointstoVecSt l st 1 v
scoped notation:50 l:51 " ↦s∗{" q "} " v:51 =>
  sourcePointstoVec l q v
scoped notation:50 l:51 " ↦s∗ " v:51 =>
  sourcePointstoVec l 1 v

scoped notation:65 f:66 " @ₜ " fn:66 =>
  hasFun (hG := sheapG_genProgG.genProgInGTarget) f fn

scoped notation:65 f:66 " @ₛ " fn:66 =>
  hasFun (hG := sheapG_genProgG.genProgInGSource) f fn

@[rocq_alias simuliris.simulang.primitive_laws.target_block_size]
abbrev targetBlockSize (l : Loc) := heapBlockSize (GF := GF) gs.sheapG_heapTarget l 1

@[rocq_alias simuliris.simulang.primitive_laws.source_block_size]
abbrev sourceBlockSize (l : Loc) := heapBlockSize (GF := GF) gs.sheapG_heapSource l 1

abbrev targetFreeable (l : Loc) := heapFreeable (GF := GF) gs.sheapG_heapTarget l 1

scoped notation:50 "† " l:51 " …?t " n:51 => targetFreeable l n
scoped notation:50 "† " l:51 " …t " n:51 => targetFreeable l (some n)
scoped notation:50 "† " l:51 " …t " "-" => targetFreeable l none

abbrev sourceFreeable (l : Loc) := heapFreeable (GF := GF) gs.sheapG_heapSource l 1

scoped notation:50 "† " l:51 " …?s " n:51 => sourceFreeable l n
scoped notation:50 "† " l:51 " …s " n:51 => sourceFreeable l (some n)
scoped notation:50 "† " l:51 " …s " "-" => sourceFreeable l none

@[rocq_alias simuliris.simulang.primitive_laws.target_globals]
abbrev targetGlobals := heapGlobals (GF := GF) gs.sheapG_heapTarget

@[rocq_alias simuliris.simulang.primitive_laws.target_global]
abbrev targetGlobal := heapGlobal (GF := GF) gs.sheapG_heapTarget

@[rocq_alias simuliris.simulang.primitive_laws.source_globals]
abbrev sourceGlobals := heapGlobals (GF := GF) gs.sheapG_heapSource

@[rocq_alias simuliris.simulang.primitive_laws.source_global]
abbrev sourceGlobal := heapGlobal (GF := GF) gs.sheapG_heapSource

end Notation

@[rocq_alias simuliris.simulang.primitive_laws.sheap_init]
theorem sheap_init {GF : BundledGFunctors} [pre : SHeapGpreS GF]
    (Pₜ : SimpLang.Prog) (gsₜ : GMap Ident Val) (Pₛ : SimpLang.Prog) (gsₛ : GMap Ident Val)
    (Tₛ : List Expr) :
    ⊢ |==> ∃ _gs : SHeapGS GF, ∀ _i : SHeapInv GF,
      (sheapInv Pₛ (stateInit gsₛ) Tₛ -∗
        stateInterp (Λ := simpLang) Pₜ (stateInit gsₜ) Pₛ (stateInit gsₛ) Tₛ) ∗
      ([∗map] f ↦ fn ∈ Pₜ, f @ₜ fn) ∗
      ([∗map] n ↦ v ∈ gsₜ, globalLoc n ↦t v ∗ targetBlockSize (globalLoc n) (some 1)) ∗
      ([∗map] f ↦ fn ∈ Pₛ, f @ₛ fn) ∗
      ([∗map] n ↦ v ∈ gsₛ, globalLoc n ↦s v ∗ sourceBlockSize (globalLoc n) (some 1)) ∗
      sourceGlobals (dom gsₛ) ∗ targetGlobals (dom gsₜ) ∗ progsAre (Λ := simpLang) Pₜ Pₛ := by
  imod heap_init gsₜ with ⟨%γₜ, Hht, #Hgt, Hpt⟩
  imod heap_init gsₛ with ⟨%γₛ, Hhs, #Hgs, Hps⟩
  imod genSimProg_init Pₜ Pₛ with ⟨%g, #HPt, #HPs⟩
  iexists (⟨g, pre.sbijPreHeapG, γₜ, γₛ⟩ : SHeapGS GF)
  imodintro
  iintro %i
  iframe Hpt Hps
  isplitl [Hht Hhs]
  · iintro Hi
    dsimp only [stateInterp, sheapGS_simulirisGS]
    iframe HPt HPs Hht Hhs Hi
  isplit
  · iapply hasProg_all_funs (hG := g.genProgInGTarget) Pₜ $$ HPt
  isplit
  · iapply hasProg_all_funs (hG := g.genProgInGSource) Pₛ $$ HPs
  iframe Hgt Hgs
  dsimp only [progsAre, stateInterp, sheapGS_simulirisGS]
  imodintro
  iintro %Pₜ' %Pₛ' %σₜ' %σₛ' %Tₛ' ⟨#HPt', #HPs', -⟩
  ihave %ht := hasProg_agree (hG := g.genProgInGTarget) Pₜ Pₜ' $$ HPt HPt'
  ihave %hs := hasProg_agree (hG := g.genProgInGSource) Pₛ Pₛ' $$ HPs HPs'
  subst Pₜ' Pₛ'
  isplit <;> ipureintro <;> rfl

section Lifting
variable {GF : BundledGFunctors} [gs : SHeapGS GF]

@[rocq_alias simuliris.simulang.primitive_laws.has_fun_target_agree]
theorem hasFun_target_agree (f : FName) (fn₁ fn₂ : Func) :
    ⊢ f @ₜ fn₁ -∗ f @ₜ fn₂ -∗ ⌜fn₁ = fn₂⌝ :=
  hasFun_agree (hG := gs.sheapG_genProgG.genProgInGTarget) f fn₁ fn₂

@[rocq_alias simuliris.simulang.primitive_laws.has_fun_source_agree]
theorem hasFun_source_agree (f : FName) (fn₁ fn₂ : Func) :
    ⊢ f @ₛ fn₁ -∗ f @ₛ fn₂ -∗ ⌜fn₁ = fn₂⌝ :=
  hasFun_agree (hG := gs.sheapG_genProgG.genProgInGSource) f fn₁ fn₂

variable [s : SHeapInv GF]
local notation "tred" => targetRed (Λ := simpLang)
local notation "sred" => sourceRed (Λ := simpLang)

@[rocq_alias simuliris.simulang.primitive_laws.target_red_global]
theorem targetRed_global (n : Ident) (Ψ : Expr → IProp GF) :
    ⊢ targetGlobal n -∗ tred sl(#(globalLoc n)) Ψ -∗ tred (.globalVar n) Ψ := by
  iintro Hg Hred
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imodintro
  ihave %hg := heapGlobal_in_ctx gs.sheapG_heapTarget σt n $$ Ht Hg
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe

@[rocq_alias simuliris.simulang.primitive_laws.source_red_global]
theorem sourceRed_global (n : Ident) (Ψ : Expr → IProp GF) (π : ThreadId) :
    ⊢ (sourceGlobal n -∗ sred sl(#(globalLoc n)) π Ψ) -∗ sred (.globalVar n) π Ψ := by
  iintro Hred
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  have hg : n ∈ State.globals σs := pool_safe_implies hsafe hT
  ihave #Hg := heapGlobal_intro_ctx gs.sheapG_heapSource n σs hg $$ Hs
  iexists sl(#(globalLoc n)), σs
  isplitr
  · ipureintro
    solve_base_step
  imodintro
  ihave Hred := Hred $$ Hg
  iframe HPt HPs Ht Hs Hred
  iapply sheapInv_pure_prim_step Ps σs _ T π _ hT ?_ $$ Hi
  intro σ hσ
  apply fill_prim_step
  apply base_prim_step
  exact BaseStep.globalVar _ _ (hσ.symm ▸ hg)

@[rocq_alias simuliris.simulang.primitive_laws.target_red_allocN]
theorem targetRed_allocN (n : Int) (v : Val) (Ψ : Expr → IProp GF) (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦t∗ List.replicate n.toNat v -∗ † l …t n.toNat -∗ tred sl(#l) Ψ) -∗
      tred (.allocN sl(#n) (.val v)) Ψ := by
  iintro Hloc
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imodintro
  ihave %hwf := heapCtx_wf gs.sheapG_heapTarget σt $$ Ht
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  rename_i b hpos hnot hfree
  imod heap_alloc gs.sheapG_heapTarget σt b n v hpos hnot hfree $$ Ht with ⟨Ht, Hn, Hm⟩
  imodintro
  dsimp only [stateUpdUsedDynBlocks, stateInitHeap, stateUpdHeap]
  iframe HPt HPs Ht Hs Hi
  iapply Hloc $$ %(dynLoc b) Hm
  unfold targetFreeable heapFreeable
  iframe Hn
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.primitive_laws.source_red_allocN]
theorem sourceRed_allocN (π : ThreadId) (n : Int) (v : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsAlloc (GF := GF)] (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦s∗ List.replicate n.toNat v -∗ † l …s n.toNat -∗ sred sl(#l) π Ψ) -∗
      sred (.allocN sl(#n) (.val v)) π Ψ := by
  iintro Hloc
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  let b := fresh (State.usedDynBlocks σs)
  iexists sl(#(dynLoc b)), stateUpdUsedDynBlocks ({b} ∪ ·) (stateInitHeap (dynLoc b) n v σs)
  isplitr
  · ipureintro
    exact alloc_fresh Ps v n σs hn hwf
  have hfree : ∀ m : Int, (State.heap σs)[dynLoc b +ₗ m]? = none := by
    intro m
    apply Option.not_isSome_iff_eq_none.mp
    intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact is_fresh _ (hwf _ (0 + m) w hw)
  imod heap_alloc gs.sheapG_heapSource σs b n v hn (is_fresh _) hfree $$ Hs with ⟨Hs, Hn, Hm⟩
  imodintro
  dsimp only [stateUpdUsedDynBlocks, stateInitHeap, stateUpdHeap]
  iframe HPt HPs Ht Hs
  isplitl [Hi]
  · iapply sheapInv_alloc Ps σs T n v K π hn hT hsafe hwf $$ Hi
  iapply Hloc $$ %(dynLoc b) Hm
  unfold sourceFreeable heapFreeable
  iframe Hn
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.primitive_laws.target_red_alloc]
theorem targetRed_alloc (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ (∀ l : Loc, l ↦t v -∗ † l …t 1 -∗ tred sl(#l) Ψ) -∗
      tred (Alloc(.val v)) Ψ := by
  iintro H
  iapply targetRed_allocN 1 v Ψ (by decide)
  iintro %l
  dsimp only [targetPointstoVec, Int.toNat_one, List.replicate_succ, List.replicate_zero]
  rw [(heapPointstoVec_singleton gs.sheapG_heapTarget l 1 v).to_eq]
  iapply H $$ %l

@[rocq_alias simuliris.simulang.primitive_laws.source_red_alloc]
theorem sourceRed_alloc (π : ThreadId) (v : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsAlloc (GF := GF)] :
    ⊢ (∀ l : Loc, l ↦s v -∗ † l …s 1 -∗ sred sl(#l) π Ψ) -∗
      sred (Alloc(.val v)) π Ψ := by
  iintro H
  iapply sourceRed_allocN π 1 v Ψ (by decide)
  iintro %l
  dsimp only [sourcePointstoVec, Int.toNat_one, List.replicate_succ, List.replicate_zero]
  rw [(heapPointstoVec_singleton gs.sheapG_heapSource l 1 v).to_eq]
  iapply H $$ %l

@[rocq_alias simuliris.simulang.primitive_laws.target_red_freeN]
theorem targetRed_freeN (vs : List Val) (l : Loc) (n : Int) (Ψ : Expr → IProp GF)
    (hn : n = vs.length) :
    ⊢ l ↦t∗ vs -∗ † l …t n.toNat -∗ († l …t - -∗ tred sl(#()) Ψ) -∗
      tred (.freeN sl(#n) sl(#l)) Ψ := by
  subst n
  rw [Int.toNat_natCast]
  unfold targetFreeable heapFreeable
  iintro Hl ⟨%hd, Hn⟩ Hsim
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  ihave Hst := (heapPointstoVec_to_st gs.sheapG_heapTarget l 1 vs).mp $$ Hl
  imod heap_free gs.sheapG_heapTarget σt l vs vs.length _ rfl hd $$ Ht Hst Hn with
    ⟨%hpos, %hdom, Hn, Ht⟩
  isplitr
  · imodintro
    ipureintro
    solve_base_step
  imodintro
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi
  iapply Hsim
  iframe Hn

@[rocq_alias simuliris.simulang.primitive_laws.target_red_free]
theorem targetRed_free (v : Val) (l : Loc) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t v -∗ † l …t 1 -∗ († l …t - -∗ tred sl(#()) Ψ) -∗
      tred (.freeN sl(#1) sl(#l)) Ψ := by
  iintro Hl Hn
  rw [← Int.toNat_one]
  iapply targetRed_freeN [v] l 1 Ψ rfl $$ [Hl] Hn
  iapply (heapPointstoVec_singleton gs.sheapG_heapTarget l 1 v).mpr $$ Hl

@[rocq_alias simuliris.simulang.primitive_laws.source_red_freeN]
theorem sourceRed_freeN (vs : List Val) (π : ThreadId) (l : Loc) (n : Int) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsFree (GF := GF)]
    (hn : n = vs.length) :
    ⊢ l ↦s∗ vs -∗ † l …s n.toNat -∗ († l …s - -∗ sred sl(#()) π Ψ) -∗
      sred (.freeN sl(#n) sl(#l)) π Ψ := by
  subst n
  rw [Int.toNat_natCast]
  unfold sourceFreeable heapFreeable
  iintro Hl ⟨%hd, Hn⟩ Hsim
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  ihave Hst := (heapPointstoVec_to_st gs.sheapG_heapSource l 1 vs).mp $$ Hl
  imod heap_free gs.sheapG_heapSource σs l vs vs.length _ rfl hd $$ Hs Hst Hn with
    ⟨%hpos, %hdom, Hn, Hs⟩
  iexists sl(#()), stateUpdHeap (freeMem l (Int.ofNat vs.length).toNat) σs
  isplitr
  · ipureintro
    exact BaseStep.freeN _ _ _ hpos hd hdom
  imodintro
  imodintro
  iframe HPt HPs Ht Hs
  isplitl [Hi]
  · iapply sheapInv_free Ps σs T vs.length l K π hpos hT hsafe hwf $$ Hi
  iapply Hsim
  iframe Hn
  ipureintro
  assumption

@[rocq_alias simuliris.simulang.primitive_laws.source_red_free]
theorem sourceRed_free (π : ThreadId) (v : Val) (l : Loc) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsFree (GF := GF)] :
    ⊢ l ↦s v -∗ † l …s 1 -∗ († l …s - -∗ sred sl(#()) π Ψ) -∗
      sred (.freeN sl(#1) sl(#l)) π Ψ := by
  iintro Hl Hn
  rw [← Int.toNat_one]
  iapply sourceRed_freeN [v] π l 1 Ψ rfl $$ [Hl] Hn
  iapply (heapPointstoVec_singleton gs.sheapG_heapSource l 1 v).mpr $$ Hl

@[rocq_alias simuliris.simulang.primitive_laws.target_red_load_sc]
theorem targetRed_load_sc (l : Loc) (q : Qp) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t{q} v -∗ (l ↦t{q} v -∗ tred (.val v) Ψ) -∗ tred (.load .sc sl(#l)) Ψ := by
  iintro Hl Hred
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  ihave %he := heap_read gs.sheapG_heapTarget σt l q v $$ Ht Hl
  obtain ⟨n, hn⟩ := he
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi
  iapply Hred $$ Hl

@[rocq_alias simuliris.simulang.primitive_laws.target_red_load_na]
theorem targetRed_load_na (l : Loc) (q : Qp) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t{q} v -∗ (l ↦t{q} v -∗ tred (.val v) Ψ) -∗ tred (.load .na1 sl(#l)) Ψ := by
  iintro Hl Hred
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imod heap_read_na gs.sheapG_heapTarget σt l q v $$ Ht Hl with ⟨%n, %hn, Ht, Hcont⟩
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi

  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imod Hcont $$ %σt Ht with ⟨%m, %hm, Ht, Hm⟩
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi
  iapply Hred $$ Hm

@[rocq_alias simuliris.simulang.primitive_laws.source_red_load_sc]
theorem sourceRed_load_sc (π : ThreadId) (l : Loc) (q : Qp) (v : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsLoad (GF := GF) .sc] :
    ⊢ l ↦s{q} v -∗ (l ↦s{q} v -∗ sred (.val v) π Ψ) -∗ sred (.load .sc sl(#l)) π Ψ := by
  iintro Hl Hred
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  ihave %he := heap_read gs.sheapG_heapSource σs l q v $$ Hs Hl
  obtain ⟨n, hn⟩ := he
  imodintro
  have h : ∃ e' σ', BaseStep Ps (.load .sc sl(#l)) σs e' σ' [] := by
    exact ⟨_, _, .loadSc _ _ _ _ hn⟩
  obtain ⟨e', σ', hstep⟩ := h
  iexists e', σ'
  isplitr
  · ipureintro
    exact hstep
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs
  isplitl [Hi]
  · iapply sheapInv_load (o := .sc) Ps σs T l v n K π hT (by assumption) (by decide) hsafe hwf $$ Hi
  iapply Hred $$ Hl

@[rocq_alias simuliris.simulang.primitive_laws.source_red_load_na]
theorem sourceRed_load_na (π : ThreadId) (l : Loc) (v : Val) (Ψ : Expr → IProp GF) (q : Qp)
    [SHeapInvSupportsLoad (GF := GF) .na1] :
    ⊢ l ↦s{q} v -∗ (l ↦s{q} v -∗ sred (.val v) π Ψ) -∗ sred (.load .na1 sl(#l)) π Ψ := by
  iintro Hl Hred
  iapply sourceRed_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  ihave %he := heap_read gs.sheapG_heapSource σs l q v $$ Hs Hl
  obtain ⟨n, hn⟩ := he
  imodintro
  let σ₁ := stateUpdHeap (·.insert l (.read (n + 1), v)) σs
  iexists Expr.val v, stateUpdHeap (·.insert l (.read n, v)) σ₁
  isplitr
  · ipureintro
    refine .step _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _ (BaseStep.loadNa1 _ _ _ _ hn)) ?_
    refine .step _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _ (BaseStep.loadNa2 l v σ₁ n ?_)) (.refl ..)
    exact Std.ExtTreeMap.getElem?_insert_self
  dsimp only [σ₁, stateUpdHeap]
  rw [insert_insert_same, insert_id hn]
  iframe HPt HPs Ht Hs
  isplitl [Hi]
  · iapply sheapInv_load (o := .na1) Ps σs T l v n K π hT hn (by decide) hsafe hwf $$ Hi
  iapply Hred $$ Hl

@[rocq_alias simuliris.simulang.primitive_laws.target_red_store_sc]
theorem targetRed_store_sc (l : Loc) (v v' : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t v' -∗ (l ↦t v -∗ tred sl(#()) Ψ) -∗ tred (.store .sc sl(#l) (.val v)) Ψ := by
  iintro Hl Hsim
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imodintro
  ihave %hl := heap_read_1 gs.sheapG_heapTarget σt l v' $$ Ht Hl
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imod heap_write gs.sheapG_heapTarget σt l v' v (.read 0) (.read 0) $$ Ht Hl with ⟨Ht, Hm⟩
  imodintro
  iframe HPt HPs Ht Hs Hi
  iapply Hsim $$ Hm

@[rocq_alias simuliris.simulang.primitive_laws.target_red_store_na]
theorem targetRed_store_na (l : Loc) (v v' : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t v' -∗ (l ↦t v -∗ tred sl(#()) Ψ) -∗ tred (.store .na1 sl(#l) (.val v)) Ψ := by
  iintro Hl Hsim
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imod heap_write_na gs.sheapG_heapTarget σt l v' v $$ Ht Hl with ⟨%hl, Ht, Hcont⟩
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi

  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imod Hcont $$ %σt Ht with ⟨%hm, Ht, Hm⟩
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe HPt HPs Ht Hs Hi
  iapply Hsim $$ Hm

@[rocq_alias simuliris.simulang.primitive_laws.source_red_store_sc]
theorem sourceRed_store_sc (π : ThreadId) (l : Loc) (v v' : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsStore (GF := GF) .sc] :
    ⊢ l ↦s v' -∗ (l ↦s v -∗ sred sl(#()) π Ψ) -∗ sred (.store .sc sl(#l) (.val v)) π Ψ := by
  iintro Hl Hsim
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  ihave %hl := heap_read_1 gs.sheapG_heapSource σs l v' $$ Hs Hl
  have h : ∃ e' σ', BaseStep Ps (.store .sc sl(#l) (.val v)) σs e' σ' [] :=
    ⟨_, _, .storeSc _ _ _ _ hl⟩
  obtain ⟨e', σ', hstep⟩ := h
  iexists e', σ'
  isplitr
  · ipureintro
    exact hstep
  inv_base_step
  imod heap_write gs.sheapG_heapSource σs l v' v (.read 0) (.read 0) $$ Hs Hl with ⟨Hs, Hm⟩
  imodintro
  iframe HPt HPs Ht Hs
  isplitl [Hi]
  · iapply sheapInv_store (o := .sc) Ps σs T l v' v K π (by assumption) hT hsafe hwf $$ Hi
  iapply Hsim $$ Hm

@[rocq_alias simuliris.simulang.primitive_laws.source_red_store_na]
theorem sourceRed_store_na (π : ThreadId) (l : Loc) (v v' : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsStore (GF := GF) .na1] :
    ⊢ l ↦s v' -∗ (l ↦s v -∗ sred sl(#()) π Ψ) -∗ sred (.store .na1 sl(#l) (.val v)) π Ψ := by
  iintro Hl Hsim
  iapply sourceRed_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  ihave %hl := heap_read_1 gs.sheapG_heapSource σs l v' $$ Hs Hl
  imod heap_write gs.sheapG_heapSource σs l v' v (.read 0) (.read 0) $$ Hs Hl with ⟨Hs, Hl⟩
  imodintro
  let σ₁ := stateUpdHeap (·.insert l (.write, v')) σs
  iexists sl(#()), stateUpdHeap (·.insert l (.read 0, v)) σ₁
  isplitr
  · ipureintro
    refine .step _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _ (BaseStep.storeNa1 _ _ _ _ hl)) ?_
    refine .step _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _ (BaseStep.storeNa2 l v' v σ₁ ?_)) (.refl ..)
    exact Std.ExtTreeMap.getElem?_insert_self
  ihave Hred := Hsim $$ Hl
  dsimp only [σ₁, stateUpdHeap]
  rw [insert_insert_same]
  iframe HPt HPs Ht Hs Hred
  ihave Hi := sheapInv_store (o := .na1) Ps σs T l v' v K π hl hT hsafe hwf $$ Hi
  dsimp only [stateUpdHeap]
  iexact Hi

@[rocq_alias simuliris.simulang.primitive_laws.target_red_call]
theorem targetRed_call (f : FName) (fn : Func) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ f @ₜ fn -∗ tred (applyFunc fn v) Ψ -∗ tred (.call sl(f#f) (.val v)) Ψ := by
  iintro Hf Hred
  iapply targetRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T ⟨HPt, HPs, Ht, Hs, Hi⟩
  imodintro
  ihave %hf := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGTarget) Pt f fn $$ HPt Hf
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iframe

@[rocq_alias simuliris.simulang.primitive_laws.source_red_call]
theorem sourceRed_call (π : ThreadId) (f : FName) (fn : Func) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ f @ₛ fn -∗ sred (applyFunc fn v) π Ψ -∗ sred (.call sl(f#f) (.val v)) π Ψ := by
  iintro Hf Hred
  iapply sourceRed_lift_base_step (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  ihave %hf := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGSource) Ps f fn $$ HPs Hf
  iexists applyFunc fn v, σs
  isplitr
  · ipureintro
    solve_base_step
  imodintro
  iframe HPt HPs Ht Hs Hred
  iapply sheapInv_pure_prim_step Ps σs _ T π _ hT ?_ $$ Hi
  intro σ _
  apply fill_prim_step
  apply base_prim_step
  exact BaseStep.call _ _ _ _ hf

@[rocq_alias simuliris.simulang.primitive_laws.sim_call]
theorem sim_call (π : ThreadId) (eₜ eₛ : Expr) (vₜ vₛ : Val) (fname : Ident) (Ψ : Expr → Expr → IProp GF)
    (ht : SimpLang.toVal eₜ = some vₜ) (hs : SimpLang.toVal eₛ = some vₛ) :
    ⊢ extRel (Λ := simpLang) π vₜ vₛ -∗
      (∀ vₜ' vₛ', extRel (Λ := simpLang) π vₜ' vₛ' -∗ Ψ (.val vₜ') (.val vₛ')) -∗
      simExpr (Λ := simpLang) Ψ π (.call sl(f#fname) eₜ) (.call sl(f#fname) eₛ) := by
  rw [← SimpLang.of_to_val _ _ ht, ← SimpLang.of_to_val _ _ hs]
  exact sim_lift_call (Λ := simpLang) Ψ fname vₜ vₛ π

@[rocq_alias simuliris.simulang.primitive_laws.sim_fork]
theorem sim_fork (π : ThreadId) (eₜ eₛ : Expr) (Ψ : Expr → Expr → IProp GF)
    [SHeapInvSupportsFork (GF := GF)] :
    ⊢ simExpr (Λ := simpLang) Ψ π sl(#()) sl(#()) -∗
      (∀ π', simExpr (Λ := simpLang) (liftPost (Λ := simpLang) (extRel (Λ := simpLang) π')) π' eₜ eₛ) -∗
      simExpr (Λ := simpLang) Ψ π (.fork eₜ) (.fork eₛ) := by
  iintro Hval Hsim
  iapply sim_lift_base_step_both (Λ := simpLang)
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %Ps %σt %σs %T %K ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imodintro
  ihave %hwf := heapCtx_wf gs.sheapG_heapSource σs $$ Hs
  isplitr
  · ipureintro
    solve_base_step
  iintro %t %efs %σt' %hs
  inv_base_step
  imodintro
  iexists sl(#()), [eₛ], σs
  isplitr
  · ipureintro
    solve_base_step
  iframe HPt HPs Ht Hs Hval
  isplitl [Hi]
  · iapply sheapInv_fork Ps σs T K π eₛ hT hsafe hwf $$ Hi
  iapply BigSepL2.bigSepL2_singleton.mpr
  iapply Hsim

@[rocq_alias simuliris.simulang.primitive_laws.sim_while_while]
theorem sim_while_while {π : ThreadId} {bₜ bₛ cₜ cₛ : Expr} (inv : IProp GF) (Ψ : Expr → Expr → IProp GF) :
    ⊢ inv -∗
      □ (inv -∗ simExpr (Λ := simpLang)
        (fun t u => iprop(Ψ t u ∨ (⌜t = .while_ cₜ bₜ⌝ ∗ ⌜u = .while_ cₛ bₛ⌝ ∗ inv))) π
        (.ite cₜ (bₜ ;; .while_ cₜ bₜ) sl(#()))
        (.ite cₛ (bₛ ;; .while_ cₛ bₛ) sl(#()))) -∗
      simExpr (Λ := simpLang) Ψ π (.while_ cₜ bₜ) (.while_ cₛ bₛ) := by
  iintro Hinit #Hstep
  iapply sim_lift_coind_pure (Λ := simpLang) inv _ _ _ _ Ψ π True True
    (ht := pure_while cₜ bₜ) (hs := pure_while cₛ bₛ) trivial trivial $$ Hstep Hinit

@[rocq_alias simuliris.simulang.primitive_laws.sim_while_rec]
theorem sim_while_rec {bₜ cₜ : Expr} {vₛ : Val}
    (inv : Val → IProp GF) (fnₛ : Func) (Ψ : Expr → Expr → IProp GF) (name : FName) (π : ThreadId) :
    ⊢ inv vₛ -∗ name @ₛ fnₛ -∗
      □ (∀ wₛ, inv wₛ -∗ simExpr (Λ := simpLang)
        (fun t u => iprop(Ψ t u ∨ (∃ y : Val, ⌜t = .while_ cₜ bₜ⌝ ∗
          ⌜u = .call sl(f#name) (.val y)⌝ ∗ inv y))) π
        (.ite cₜ (bₜ ;; .while_ cₜ bₜ) sl(#()))
        (applyFunc fnₛ wₛ)) -∗
      simExpr (Λ := simpLang) Ψ π (.while_ cₜ bₜ) (.call sl(f#name) (.val vₛ)) := by
  iintro Hinv #HrecS #Hstep
  iapply sim_lift_base_coind (Λ := simpLang)
    (fun t u => iprop(∃ y : Val, ⌜t = .while_ cₜ bₜ⌝ ∗
          ⌜u = .call sl(f#name) (.val y)⌝ ∗ inv y)) _ _ Ψ π $$ [] [Hinv]
  rotate_left
  · iexists vₛ
    iframe Hinv
    isplit <;> ipureintro <;> rfl
  imodintro
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %t %u %Pt %Ps %σt %σs %T %K He ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  icases He with ⟨%wₛ, %het, %heu, Hinv⟩
  subst t u
  obtain ⟨hT, hsafe⟩ := h
  ihave Hsim := Hstep $$ %wₛ Hinv
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t' %efs %σt' %hstep
  inv_base_step
  imodintro
  iexists applyFunc fnₛ wₛ, σs
  ihave %hs := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGSource) Ps name fnₛ $$ HPs HrecS
  iframe HPt HPs Ht Hs Hsim
  isplitr
  · ipureintro
    solve_base_step
  iapply sheapInv_pure_prim_step Ps σs _ T π _ hT ?_ $$ Hi
  intro σ _
  apply fill_prim_step
  apply base_prim_step
  solve_base_step

@[rocq_alias simuliris.simulang.primitive_laws.sim_rec_while]
theorem sim_rec_while {bₛ cₛ : Expr} {vₜ : Val}
    (inv : Val → IProp GF) (fnₜ : Func) (Ψ : Expr → Expr → IProp GF) (name : FName) (π : ThreadId) :
    ⊢ inv vₜ -∗ name @ₜ fnₜ -∗
      □ (∀ wₜ, inv wₜ -∗ simExpr (Λ := simpLang)
        (fun t u => iprop(Ψ t u ∨ (∃ x : Val, ⌜t = .call sl(f#name) (.val x)⌝ ∗
          ⌜u = .while_ cₛ bₛ⌝ ∗ inv x))) π
        (applyFunc fnₜ wₜ)
        (.ite cₛ (bₛ ;; .while_ cₛ bₛ) sl(#()))) -∗
      simExpr (Λ := simpLang) Ψ π (.call sl(f#name) (.val vₜ)) (.while_ cₛ bₛ) := by
  iintro Hinv #HrecT #Hstep
  iapply sim_lift_base_coind (Λ := simpLang)
    (fun t u => iprop(∃ x : Val, ⌜t = .call sl(f#name) (.val x)⌝ ∗
          ⌜u = .while_ cₛ bₛ⌝ ∗ inv x)) _ _ Ψ π $$ [] [Hinv]
  rotate_left
  · iexists vₜ
    iframe Hinv
    isplit <;> ipureintro <;> rfl
  imodintro
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %t %u %Pt %Ps %σt %σs %T %K He ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  icases He with ⟨%wₜ, %het, %heu, Hinv⟩
  subst t u
  obtain ⟨hT, hsafe⟩ := h
  ihave Hsim := Hstep $$ %wₜ Hinv
  ihave %ht := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGTarget) Pt name fnₜ $$ HPt HrecT
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t' %efs %σt' %hstep
  inv_base_step
  imodintro
  have h : ∃ u' σ', BaseStep Ps (.while_ cₛ bₛ) σs u' σ' [] :=
    ⟨_, _, .while_ _ _ _⟩
  obtain ⟨u', σ', hu⟩ := h
  iexists u', σ'
  inv_base_step
  iframe HPt HPs Ht Hs Hsim
  iapply sheapInv_pure_prim_step Ps σs _ T π _ hT ?_ $$ Hi
  intro σ _
  apply fill_prim_step
  apply base_prim_step
  solve_base_step

@[rocq_alias simuliris.simulang.primitive_laws.sim_rec_rec]
theorem sim_rec_rec {vₜ vₛ : Val}
    (inv : Val → Val → IProp GF) (fnₜ fnₛ : Func) (Ψ : Expr → Expr → IProp GF) (recₜ recₛ : FName) (π : ThreadId) :
    ⊢ inv vₜ vₛ -∗ recₜ @ₜ fnₜ -∗ recₛ @ₛ fnₛ -∗
      □ (∀ wₜ wₛ, inv wₜ wₛ -∗ simExpr (Λ := simpLang)
        (fun t u => iprop(Ψ t u ∨ (∃ x y : Val, ⌜t = .call sl(f#recₜ) (.val x)⌝ ∗
          ⌜u = .call sl(f#recₛ) (.val y)⌝ ∗ inv x y))) π
        (applyFunc fnₜ wₜ)
        (applyFunc fnₛ wₛ)) -∗
      simExpr (Λ := simpLang) Ψ π (.call sl(f#recₜ) (.val vₜ)) (.call sl(f#recₛ) (.val vₛ)) := by
  iintro Hinv #HrecT #HrecS #Hstep
  iapply sim_lift_base_coind (Λ := simpLang)
    (fun t u => iprop(∃ x y : Val, ⌜t = .call sl(f#recₜ) (.val x)⌝ ∗
          ⌜u = .call sl(f#recₛ) (.val y)⌝ ∗ inv x y)) _ _ Ψ π $$ [] [Hinv]
  rotate_left
  · iexists vₜ, vₛ
    iframe Hinv
    isplit <;> ipureintro <;> rfl
  imodintro
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %t %u %Pt %Ps %σt %σs %T %K He ⟨⟨HPt, HPs, Ht, Hs, Hi⟩, %h⟩
  icases He with ⟨%wₜ, %wₛ, %het, %heu, Hinv⟩
  subst t u
  obtain ⟨hT, hsafe⟩ := h
  ihave Hsim := Hstep $$ %wₜ %wₛ Hinv
  ihave %ht := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGTarget) Pt recₜ fnₜ $$ HPt HrecT
  ihave %hs := hasProg_hasFun_agree (hG := gs.sheapG_genProgG.genProgInGSource) Ps recₛ fnₛ $$ HPs HrecS
  imodintro
  isplitr
  · ipureintro
    solve_base_step
  iintro %t' %efs %σt' %hstep
  inv_base_step
  imodintro
  have h : ∃ u' σ', BaseStep Ps (.call sl(f#recₛ) (.val wₛ)) σs u' σ' [] :=
    ⟨_, _, .call _ _ _ _ hs⟩
  obtain ⟨u', σ', hu⟩ := h
  iexists u', σ'
  inv_base_step
  iframe HPt HPs Ht Hs Hsim
  iapply sheapInv_pure_prim_step Ps σs _ T π _ hT ?_ $$ Hi
  intro σ _
  apply fill_prim_step
  apply base_prim_step
  solve_base_step

end Lifting
end Simuliris.SimuLang
