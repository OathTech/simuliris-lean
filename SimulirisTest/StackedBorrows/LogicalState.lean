module

import Simuliris.StackedBorrows.LogicalState

namespace Simuliris.StackedBorrows.Test
open BorLang GMap Stdpp Iris Iris.BI

local stepindex Nat

example {A : Type} [Inhabited A] (xs : List A) (i : Nat) (hi : xs.length ≤ i) :
    xs !!! i = default := by
  rw [listLookupTotal, List.getElem?_eq_none hi]
  rfl

example (σ : State) (t : PtrId) : IsFreshTag σ (.tagged t) ↔ (σ.snp : Int) ≤ t := Iff.rfl

example : SBorGpreS (GFunctors.bundle sborSig) := inferInstance

variable {GF : BundledGFunctors}
local bi (IProp GF)

theorem initializeBorrowState [SBorGpreS GF] (Pₜ Pₛ : Prog) (T : List Expr) :
    ⊢ |==> ∃ _gs : SBorGS GF,
      borInterp scRel initState initState ∗ progsAre (Λ := borLang) Pₜ Pₛ := by
  imod sbor_init Pₜ Pₛ T with ⟨%gs, Hsi, -, -, Hprogs⟩
  dsimp only [stateInterp, sborGS_simulirisGS]
  icases Hsi with ⟨-, -, Hbor⟩
  imodintro
  iexists gs
  iframe Hbor Hprogs

variable [BorStateGS GF]

-- Allocation in inv_accessors.v:184 followed by lookup at line 249.
theorem allocateAndCheck (l : Loc) (nt : PtrId) (T : Ty) (M : TaggedHeap)
    (hf : ∀ l' : Loc, M[(nt,l')]? = none) :
    ⊢ ghost_map_auth (heapViewTargetName GF) (.own 1) M ==∗
      l ↦t∗[.local_]{nt} (List.replicate (tsize T) .poison) ∗
      ⌜∀ i : Nat, i < tsize T →
        (arrayTagMap l nt (List.replicate (tsize T) .poison) ∪ₘ M)[(nt, l +ₗ i)]? =
          some Scalar.poison⌝ := by
  iintro Hauth
  imod ghostMap_arrayTag_insert _ M (List.replicate (tsize T) .poison) nt l
    (fun _ _ => hf _) $$ Hauth with ⟨Hp, Hauth⟩
  ihave %hl := ghostMap_arrayTag_lookup $$ Hauth Hp
  imodintro
  isplitl [Hp]
  · dsimp only [arrayTagTarget, arrayTag, tkToFrac]
    iexact Hp
  ipureintro
  intro i hi
  rw [hl i (by simpa using hi)]
  simp [hi]

-- steps_refl.v:475 uses a total lookup only after the length check.
theorem indexedPublicPointer (vₜ vₛ : Value) (i : Nat) (l : Loc) (t : PtrId)
    (hi : (i : Int) < vₜ.length) (hs : vₛ !!! i = Scalar.ptr l (.tagged t)) :
    ⊢ valueRel vₜ vₛ -∗ ⌜vₜ !!! i = Scalar.ptr l (.tagged t)⌝ ∗ t $$ᵏ .pub := by
  iintro Hv
  ihave Hsc := valueRel_lookup_total vₜ vₛ i hi $$ Hv
  rw [hs]
  iapply scRel_ptr_source $$ Hsc

example (l : Loc) (t : PtrId) : ⊢ scRel (.ptr l (.tagged t)) .poison := true_intro

example (l : Loc) (t : PtrId) : scRel .poison (.ptr l (.tagged t)) ⊢ False := by
  iintro H
  ihave %h := scRel_poison_target $$ H
  contradiction

#print axioms stateRel_upd_pub_both
#print axioms stateRel_upd_priv_target
#print axioms stateRel_upd_priv_source
#print axioms callSetInterp_remove
#print axioms locControlled_protected_authoritative
#print axioms domAgreeOnTag_difference
#print axioms pubCid_endCall
#print axioms callId_make_public
#print axioms tagTaintedInterp_insert
#print axioms tagTaintedInterp_lookup
#print axioms tagTaintedInterp_retag
#print axioms tagTaintedInterp_alloc
#print axioms borInterp_get_pure
#print axioms domAgreeOnTag_arrayTagMap
#print axioms ghostMap_arrayTag_update
#print axioms ghostMap_arrayTag_insert
#print axioms ghostMap_arrayTag_delete
#print axioms ghostMap_arrayTag_tk
#print axioms scRel_ptr_target
#print axioms rrel_place_source
#print axioms valueRel_lookup
#print axioms valueRel_lookup_total
#print axioms valueRel_app
#print axioms sborGS_simulirisGS
#print axioms sbor_init
#print axioms initializeBorrowState
#print axioms allocateAndCheck
#print axioms indexedPublicPointer

end Simuliris.StackedBorrows.Test
