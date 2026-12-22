module

import Simuliris.StackedBorrows.StepsAccess

namespace Simuliris.StackedBorrows.Test

theorem readPreserves (α α' : Stacks) (cs : CallIdSet) (l : Loc) (n p c : Nat) (t : Tag)
    (h : memoryRead α cs l t n = some α') (hw : WfStacks α p c) (hne : WfNonEmpty α) :
    WfStacks α' p c ∧ WfNonEmpty α' :=
  ⟨forEach_access1_stackItem _ _ cs _ l n t .read _ h hw,
   forEach_access1_non_empty _ cs l n t .read _ h hne⟩

theorem deallocBlocked (prior after : Stack) (it : Item) (t : Tag) (cs : CallIdSet)
    (hp : isActiveProtector cs it) : dealloc1 (prior ++ it :: after) t cs = none := by
  cases hd : dealloc1 (prior ++ it :: after) t cs with
  | none => rfl
  | some u =>
    obtain ⟨_, _, _, hn, _⟩ := dealloc1_Some _ _ _ (Option.isSome_iff_exists.mpr ⟨u, hd⟩)
    exact (hn it (List.mem_append_right _ List.mem_cons_self) hp).elim

example (α α' : Stacks) (cs : CallIdSet) (l : Loc) (t : Tag) (n : Nat)
    (h : memoryDeallocated α cs l t n = some α') (i : Nat) (hi : i < n) :
    α'[l +ₗ i]? = none :=
  (forEach_dealloc_lookup α l n (fun stk => do dealloc1 stk t cs; return []) α' h).1 i hi

#print axioms access1_in_stack
#print axioms access1_read_eq
#print axioms readPreserves
#print axioms forEach_dealloc_lookup_Some
#print axioms freeMem_dom
#print axioms memoryDeallocated_delete
#print axioms dealloc1_singleton_Some
#print axioms deallocBlocked

end Simuliris.StackedBorrows.Test
