module

import Simuliris.SimuLang.LogicalHeap
meta import Simuliris.SimuLang.LogicalHeap

namespace Simuliris.SimuLang.Test
open Iris Iris.BI SimpLang GMap
local stepindex Nat

section
private abbrev heapGF := GFunctors.bundle heapSig
local bi (IProp heapGF)

-- Clients use the transport proof. The opaque inclusion witness computes
-- the concrete slot numbers at runtime.
example : heapGF (HeapG.heapInG (GF := heapGF)).τ = heapGF 0 := by
  fail_if_success rfl
  exact (HeapG.heapInG (GF := heapGF)).transp
example : heapGF (HeapG.heapBlockSizeInG (GF := heapGF)).elem.τ = heapGF 1 :=
  (HeapG.heapBlockSizeInG (GF := heapGF)).elem.transp
example : heapGF (HeapG.heapGlobalsInG (GF := heapGF)).τ = heapGF 2 :=
  (HeapG.heapGlobalsInG (GF := heapGF)).transp

#guard (HeapG.heapInG (GF := heapGF)).τ == 0
#guard (HeapG.heapBlockSizeInG (GF := heapGF)).elem.τ == 1
#guard (HeapG.heapGlobalsInG (GF := heapGF)).τ == 2

-- The two allocations in primitive_laws.v:229–230 use one signature.
private theorem initialHeaps (gsₜ gsₛ : GMap Ident Val) :
    ⊢ |==> ∃ γₜ γₛ, heapCtx γₜ (stateInit gsₜ) ∗ heapCtx γₛ (stateInit gsₛ) ∗
      heapGlobals γₜ (dom gsₜ) ∗ heapGlobals γₛ (dom gsₛ) ∗
      ([∗map] n ↦ v ∈ gsₜ, heapPointsto γₜ (globalLoc n) (.read 0) 1 v ∗
        heapBlockSize γₜ (globalLoc n) 1 (some 1)) ∗
      ([∗map] n ↦ v ∈ gsₛ, heapPointsto γₛ (globalLoc n) (.read 0) 1 v ∗
        heapBlockSize γₛ (globalLoc n) 1 (some 1)) := by
  imod heap_init gsₜ with ⟨%γₜ, Ht, #Hgt, Hpt⟩
  imod heap_init gsₛ with ⟨%γₛ, Hs, #Hgs, Hps⟩
  imodintro
  iexists γₜ
  iexists γₛ
  iframe Ht Hs Hgt Hgs Hpt Hps

end

section
variable {GF : BundledGFunctors} [HeapG GF] (γ : HeapNames)
local bi (IProp GF)

example : @heapPointsto = @heapPointstoDef := by
  fail_if_success rfl
  funext gf h names
  exact @heapPointsto_eq gf h names

example : @heapBlockSize = @heapBlockSizeDef := by
  fail_if_success rfl
  funext gf h names
  exact @heapBlockSize_eq gf h names

example : heapGlobals (GF := GF) γ = heapGlobalsDef (GF := GF) γ := by
  fail_if_success rfl
  exact heapGlobals_eq γ

example : heapGlobal (GF := GF) γ = heapGlobalDef (GF := GF) γ := by
  fail_if_success rfl
  exact heapGlobal_eq γ

-- A caller can split the cell independently of its position in the heap.
example (l : Loc) (v : Val) (p q : Qp) :
    heapPointsto γ l (.read 0) p v ⊢
    heapPointsto γ l (.read 0) q v -∗ heapPointsto γ l (.read 0) (p + q) v := by
  iintro Hp Hq
  iframe Hp Hq

-- Exercise the vector conversion and consume the live size. The returned
-- ownership is the tombstone, with the updated heap context.
private theorem allocFree (σ : State) (b : DynBlock) (n : Nat) (v : Val) (hn : 0 < n)
    (hnot : b ∉ σ.usedDynBlocks) (hfree : ∀ i : Int, σ.heap[dynLoc b +ₗ i]? = none) :
    ⊢ heapCtx γ σ ==∗ heapBlockSize γ (dynLoc b) 1 none ∗
      heapCtx γ (stateUpdHeap (freeMem (dynLoc b) n)
        ⟨heapArray (dynLoc b) (List.replicate n v) ∪ₘ σ.heap,
          {b} ∪ σ.usedDynBlocks, σ.globals⟩) := by
  iintro Hσ
  imod heap_alloc γ σ b n v (by omega) hnot hfree $$ Hσ with ⟨Hσ, Hsize, Hvec⟩
  rw [Int.toNat_natCast]
  ihave Hst := (heapPointstoVec_to_st γ (dynLoc b) 1 (List.replicate n v)).mp $$ Hvec
  have hsize : some n = some (List.replicate n v).length := by simp
  imod heap_free γ _ (dynLoc b) (List.replicate n v) n _ (by simp) rfl $$
      Hσ Hst [Hsize] with ⟨-, -, Hsize, Hσ⟩
  · rw [← hsize]
    iexact Hsize
  rw [Int.toNat_natCast]
  imodintro
  iframe Hsize Hσ

-- The second phase accepts the heap returned by the first phase.
private theorem readBothPhases (σ : State) (l : Loc) (q : Qp) (v : Val) :
    ⊢ heapCtx γ σ -∗ heapPointsto γ l (.read 0) q v ==∗
      ∃ σ', heapCtx γ σ' ∗ heapPointsto γ l (.read 0) q v := by
  iintro Hσ Hpt
  imod heap_read_na γ σ l q v $$ Hσ Hpt with ⟨%n, -, Hσ, Hdone⟩
  imod Hdone $$ %_ Hσ with ⟨%m, -, Hσ, Hpt⟩
  imodintro
  iexists _
  iframe Hσ Hpt

end

#print axioms initialHeaps
#print axioms allocFree
#print axioms readBothPhases
#print axioms toHeap_valid
#print axioms heapGlobals_agree
#print axioms heapPointsto_split
#print axioms heapPointsto_combine_0
#print axioms heapPointsto_ne
#print axioms heapPointstoVec_op
#print axioms heapPointstoVecSt_combine
#print axioms heapBlockSize_inj
#print axioms heapBlockSize_lookup
#print axioms heap_alloc
#print axioms heap_free
#print axioms heapPointsto_lookup
#print axioms heapPointsto_lookup_1
#print axioms heap_read_na
#print axioms heap_write_na
#print axioms heap_init

end Simuliris.SimuLang.Test
