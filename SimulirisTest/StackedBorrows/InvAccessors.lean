module

import Simuliris.StackedBorrows.InvAccessors

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat

variable {GF : BundledGFunctors} [BorStateGS GF]
local bi (IProp GF)

-- steps_opt.v:885–901. The protected array proof returns the same tag and call.
theorem protectedWriteChecks (σₜ σₛ : State) (l : Loc) (t : PtrId) (c : CallId)
    (M : CallSet) (v v' : Value) (h : v'.length = v.length)
    (hin : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ i)) :
    ⊢ borInterp scRel σₜ σₛ -∗ c @@ M -∗ t $$ᵏ .unq -∗ l ↦t∗[.unq]{t} v ==∗
      ⌜memoryWritten σₜ.sst σₜ.scs l (.tagged t) v.length = some σₜ.sst⌝ ∗
      borInterp scRel (stateUpdMem (writeMem l v') σₜ) σₛ ∗
      l ↦t∗[.unq]{t} v' ∗ c @@ M ∗ t $$ᵏ .unq := by
  iintro Hbor Hc Htag Ht
  ihave %hread := borInterp_readN_target_protected _ _ _ _ _ _ _ _ hin $$ Hbor Ht Htag Hc
  imod borInterp_writeN_target_protected _ _ _ _ _ v' _ _ hin $$ Hbor Ht Htag Hc %h
    with ⟨Hbor, Ht, Hc, Htag⟩
  imodintro
  iframe Hbor Ht Hc Htag
  ipureintro
  apply memoryWritten_access1
  intro i hi
  have ho := hread.2 i hi
  obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ ho
  exact ⟨stk, hs, borStateOwn_access1_write _ _ _ _ _ (.inr rfl) ho hs⟩

-- steps_refl.v:392–401. An access at a public tag excludes private ownership.
example (σₛ σₜ : State) (l : Loc) (t : PtrId) (tg : Tag) (stk : Stack)
    (Mtag : TagMap) (Mc : CallMap) (Mₜ Mₛ : TaggedHeap)
    (hs : σₛ.sst[l]? = some stk) (ha : (access1 stk .read tg σₛ.scs).isSome)
    (ht : TagInterp Mtag Mₜ Mₛ σₜ σₛ) (hc : CallSetInterp Mc σₜ) (hw : StateWf σₜ)
    (hp : UntaggedOrPublic Mtag tg) :
    stateRel scRel Mtag Mₜ Mc σₜ σₛ ⊢ ⌜¬ PrivLoc Mtag Mₜ Mc t l⌝ := by
  iintro #Hrel
  ihave %hcall := stateRel_calls_eq $$ Hrel
  ihave %hst := stateRel_stacks_eq $$ Hrel
  ipureintro
  intro h
  apply priv_pub_access_UB _ .read _ _ _ tg stk _ _ _ _ _ _ h ht hc hw hp
  · rw [← hst]
    exact hs
  · rw [← hcall]
    exact ha

#print axioms locControlled_alloc_update
#print axioms stateRel_alloc_update
#print axioms borInterp_alloc_local
#print axioms borInterp_readN_target_local
#print axioms borInterp_readN_target_protected
#print axioms borInterp_readN_source_protected
#print axioms locControlled_write_update
#print axioms borInterp_writeN_source_local
#print axioms borInterp_writeN_target_local
#print axioms borInterp_writeN_target_protected
#print axioms borInterp_writeN_source_protected
#print axioms locControlled_dealloc_update
#print axioms locControlled_retag_ref
#print axioms locControlled_retag_update
#print axioms priv_pub_access_UB
#print axioms privLoc_UB_retag_access_eq
#print axioms memoryRead_access1
#print axioms borStateOwn_access1_write
#print axioms protectedWriteChecks

end Simuliris.StackedBorrows.Test
