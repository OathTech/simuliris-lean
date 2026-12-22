module

import Simuliris.StackedBorrows.StepsRetag

namespace Simuliris.StackedBorrows.Test

theorem protectedEntrySurvives (α α' : Stacks) (n n' : PtrId) (cs : CallIdSet)
    (p l : Loc) (c c' : CallId) (t : PtrId) (old new : Tag) (k : RetagKind)
    (pk : PointerKind) (ty : Ty)
    (rt : retag α n cs c l old k pk ty = some ((new, α'), n'))
    (hc : c' ∈ cs) (lt : t < n)
    (h : ∃ s pm, α[p]? = some s ∧ Item.mk pm (.tagged t) (some c') ∈ s ∧ pm ≠ .disabled) :
    t < n' ∧ ∃ s' pm, α'[p]? = some s' ∧ Item.mk pm (.tagged t) (some c') ∈ s' ∧ pm ≠ .disabled := by
  obtain ⟨s, pm, hs, hi, enabled⟩ := h
  have le := retag_change_nxtp _ _ _ _ _ _ _ _ _ _ _ _ rt
  obtain ⟨s', hs', hi'⟩ := retag_item_active_preserving _ _ _ _ _ _ _ _ _ _ _ _ rt
    p s (.tagged t) c' pm hs hc hi
  exact ⟨Nat.lt_of_lt_of_le lt le, s', pm, hs', hi', enabled⟩

theorem sharedRetagActive (α α' : Stacks) (cs : CallIdSet) (n n' t : PtrId)
    (l : Loc) (old : Tag) (ty : Ty) (p : Option CallId) (fr : isFreeze ty)
    (rt : retagRef α cs n l old ty .sharedRef p = some ((.tagged t, α'), n'))
    (i : Nat) (lt : i < tsize ty) :
    ∃ s, α'[l +ₗ i]? = some s ∧ t ∈ activeSRO s :=
  tagOnTop_shr_activeSRO _ _ _ (tagOnTop_retagRef_shr _ _ _ _ _ _ _ _ _ _ fr rt i lt)

#print axioms access1_activePreserving
#print axioms forEach_access1_lookup_inv
#print axioms access1_head_preserving
#print axioms access1_activeSRO_preserving
#print axioms access1_write_remove_incompatible_head
#print axioms access1_read_replace_incompatible_head
#print axioms access1_write_remove_incompatible_activeSRO
#print axioms access1_incompatible_head_protector
#print axioms tag_SRO_top_access
#print axioms tagOnTop_write
#print axioms tagOnTop_retagRef_uniq
#print axioms sharedRetagActive
#print axioms StepsRetag.visitFreezeSensitive_stacks_unchanged
#print axioms retag_Some
#print axioms retag_Some_Ref
#print axioms retag_Some_local
#print axioms retag_item_in
#print axioms retag_item_activeSRO_preserving
#print axioms retag_item_head_preserving
#print axioms protectedEntrySurvives
#print axioms retag_fnEntry_item_active

end Simuliris.StackedBorrows.Test
