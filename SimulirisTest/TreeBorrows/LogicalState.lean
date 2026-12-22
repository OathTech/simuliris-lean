module

import Simuliris.TreeBorrows.LogicalState
import Simuliris.TreeBorrows.StepsProgress
public meta import Simuliris.TreeBorrows.LogicalState

namespace Simuliris.TreeBorrows.Test
open BorLang GMap Stdpp Iris Iris.BI

local stepindex Nat

example {T : Type _} (b s : Int) (xs ys zs : List T) (h : writeRange b s xs ys = some zs) :
    ∃ i, writeRangeToList i xs ys = zs ∧ s = b + i ∧ (i : Int) + xs.length ≤ ys.length :=
  write_range_to_list_is_Some b s xs ys zs h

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

-- The whole heaplet is one ghost element. A subsequent lookup can
-- recover a particular offset as in inv_accessors.v:388.
theorem allocateAndCheck (l : Loc) (nt : Tag) (v : Value) (M : TaggedHeap)
    (hf : M[(nt, l.1)]? = none) :
    ⊢ ghost_map_auth (heapViewTargetName GF) (.own 1) M ==∗
      l ↦t∗[.local_]{nt} v ∗
      ⌜∀ i : Nat, heapletLookup (arrayTagMap l nt v ∪ₘ M) (nt, l +ₗ i) = v[i]?⌝ := by
  iintro Hauth
  imod ghost_map_array_tag_insert _ M v nt l .local_ hf $$ Hauth with ⟨Hp, Hauth⟩
  imodintro
  isplitl [Hp]
  · iexact Hp
  ipureintro
  intro i
  dsimp only [heapletLookup, shiftLoc, arrayTagMap]
  rw [singleton_union, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, list_to_heaplet_nth]

theorem indexedPublicPointer (vₜ vₛ : Value) (i : Nat) (l : Loc) (t : Tag)
    (hi : (i : Int) < vₜ.length) (hs : vₛ !!! i = Scalar.ptr l t) :
    ⊢ valueRel vₜ vₛ -∗ ⌜vₜ !!! i = Scalar.ptr l t⌝ ∗ t $$ᵏ .pub := by
  iintro Hv
  ihave Hsc := valueRel_lookup_total vₜ vₛ i hi $$ Hv
  rw [hs]
  iapply scRel_ptr_source $$ Hsc

example (l : Loc) (t : Tag) : ⊢ scRel (.ptr l t) .poison := scRel_source_poison _

example (l : Loc) (t : Tag) : scRel .poison (.ptr l t) ⊢ False := by
  iintro H
  ihave %h := scRel_poison_target $$ H
  contradiction

theorem taintWitness (σ : State) (t : Tag) (l : Loc) (v : Value) (sz : Nat) :
    ⊢ tagTaintedInterp σ -∗ isPoison v l t sz -∗
      ⌜∃ i : Nat, i < sz ∧ DisabledTag σ.scs σ.strs σ.snp t (l +ₗ i)⌝ := by
  iintro Htaint Hp
  ihave %he := isPoison_length $$ Hp
  unfold isPoison
  icases Hp with ⟨%i, %hi, Hel⟩
  ihave %hd := tagTaintedInterp_lookup $$ Hel Htaint
  exact pure_intro ⟨i, he ▸ hi.1, hd⟩

theorem writeAndRead (l w : Loc) (v vals out : Value) (hp : Mem)
    (h : writeRange l.2 w.2 vals v = some out) (hb : l.1 = w.1)
    (hh : ∀ i : Nat, i < v.length → hp[l +ₗ i]? = v[i]?) :
    readMem l v.length (writeMem w vals hp) = some out := by
  obtain ⟨_, rfl, hw⟩ := write_range_write_memory _ _ _ _ _ _ h hb hh
  exact readMem_values' _ _ _ _ (write_range_same_length _ _ _ _ _ h).symm hw

#guard readRange (-2) 2 (listToHeaplet [3, 7, 8] (-3)) == some [7, 8]
#guard readRange (-2) 3 (listToHeaplet [3, 7, 8] (-3)) == none
#guard writeRange (-3) (-2) [1, 2] [3, 7, 8] == some [3, 1, 2]
#guard writeRange (-3) (-4) [1] [3, 7, 8] == none
#guard writeRange (-3) 0 ([] : List Nat) [3, 7, 8] == some [3, 7, 8]
#guard writeRangeToList 1 [9, 10] [2, 3] == [2, 9]

#print axioms heaplet_lookup_insert_ne
#print axioms log_prot_le_trans
#print axioms stateRel_upd_pub_both
#print axioms stateRel_upd_priv_target
#print axioms stateRel_upd_priv_source
#print axioms callSetInterp_access
#print axioms dom_agree_on_tag_source_insert_same_dom
#print axioms pubCid_endCall
#print axioms callId_make_public
#print axioms tagTaintedInterp_insert
#print axioms tagTaintedInterp_lookup
#print axioms borInterp_get_pure
#print axioms list_to_heaplet_dom_2
#print axioms read_range_list_to_heaplet_read_memory_strict
#print axioms read_range_list_to_heaplet_read_memory
#print axioms write_range_write_memory
#print axioms write_range_write_memory_smaller
#print axioms write_range_to_list_lookup_inv
#print axioms write_range_to_list_lookup
#print axioms read_range_heaplet_to_list
#print axioms ghost_map_array_tag_update
#print axioms ghost_map_array_tag_insert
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
#print axioms taintWitness
#print axioms writeAndRead

end Simuliris.TreeBorrows.Test
