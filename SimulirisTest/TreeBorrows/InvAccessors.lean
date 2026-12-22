module

import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.StepsProgress
public meta import Simuliris.TreeBorrows.LogicalState

namespace Simuliris.TreeBorrows.Test
open BorLang GMap Stdpp Iris Iris.BI

local stepindex Nat
variable {GF : BundledGFunctors} [BorStateGS GF]
local bi (IProp GF)

theorem localTargetRead (σₜ σₛ : State) (Mcall : CallMap) (Mtag : TagMap)
    (Mₜ Mₛ : TaggedHeap) (t : Tag) (l : Loc) (v : Value) :
    ⊢ borInterpInner scRel σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦t∗[.local_]{t} v -∗
      t $$ᵏ .local_ -∗ ⌜readMem l v.length σₜ.shp = some v⌝ := by
  iintro Hbor Hp Htag
  ihave ⟨%hh, -⟩ := bor_interp_readN_target_local $$ Hbor Hp Htag
  ipureintro
  exact readMem_values' l v.length σₜ.shp v rfl hh

theorem sourceReadAfterAccess (b : Bool) (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (rd hl : Loc)
    (tk : TagKind) (n : Nat) (v w : Value)
    (hr : readRange rd.2 n (listToHeaplet v hl.2) = some w) (hb : hl.1 = rd.1)
    (hn : w.length ≠ 0) (ht : TreesContain t σₛ.strs rd.1)
    (ha : (applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read σₛ.scs t
      (rd.2, w.length)) rd.1 σₛ.strs).isSome) :
    ⊢ borInterpInner scRel σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ hl ↦s∗[tk]{t} v -∗
      t $$ᵏ tk -∗ ⌜readMem rd n σₛ.shp = some w⌝ := by
  iintro Hbor Hp Htag
  ihave ⟨%it, %tr, %hh⟩ :=
    bor_interp_readN_source_after_accesss b σₜ σₛ Mcall Mtag Mₜ Mₛ t rd hl tk n v w hr hb hn ht ha
      $$ Hbor Hp Htag
  ipureintro
  exact read_range_list_to_heaplet_read_memory_strict hl rd n v w σₛ.shp hr hb
    (fun i hi => (hh.2.2 i hi).2)

#print axioms loc_controlled_alloc_update
#print axioms bor_interp_readN_target_protected
#print axioms bor_interp_readN_source_protected
#print axioms tag_protected_for_trees_equal
#print axioms bor_interp_readN_target_after_accesss
#print axioms loc_controlled_dealloc_update
#print axioms localTargetRead
#print axioms sourceReadAfterAccess

end Simuliris.TreeBorrows.Test
