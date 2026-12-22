/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_list.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Defs

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Entry witnesses and uniqueness of tags through stack operations. -/

@[expose] public section

namespace Simuliris.StackedBorrows

@[rocq_alias simuliris.stacked_borrows.steps_list.tagged_sublist]
def TaggedSublist (stk₁ stk₂ : Stack) :=
  ∀ it₁ ∈ stk₁, ∃ it₂ ∈ stk₂, it₁.tg = it₂.tg ∧ it₁.protector = it₂.protector ∧
    (it₁.perm ≠ .disabled → it₂.perm = it₁.perm)

@[instance_reducible] def taggedLE : LE Stack := ⟨TaggedSublist⟩

@[rocq_alias simuliris.stacked_borrows.steps_list.tagged_sublist_preorder]
instance taggedSublistPreorder : @Std.IsPreorder Stack taggedLE := by
  refine @Std.IsPreorder.mk Stack taggedLE ?_ ?_
  · exact fun _ it h => ⟨it, h, rfl, rfl, fun _ => rfl⟩
  · intro a b c hab hbc it hi
    obtain ⟨it', hi', ht, hp, hd⟩ := hab it hi
    obtain ⟨it'', hi'', ht', hp', hd'⟩ := hbc it' hi'
    refine ⟨it'', hi'', ht.trans ht', hp.trans hp', fun h => ?_⟩
    exact (hd' (by rw [hd h]; exact h)).trans (hd h)

instance : Std.Refl TaggedSublist := ⟨@Std.IsPreorder.le_refl Stack taggedLE taggedSublistPreorder⟩
instance : Trans TaggedSublist TaggedSublist TaggedSublist :=
  ⟨fun h₁ h₂ => @Std.IsPreorder.le_trans Stack taggedLE taggedSublistPreorder _ _ _ h₁ h₂⟩

@[rocq_alias simuliris.stacked_borrows.steps_list.tagged_sublist_proper]
theorem taggedSublist_proper (stk : Stack) {a b : Stack} (h : a ⊆ b) (ha : TaggedSublist stk a) :
    TaggedSublist stk b := by
  intro it hi
  obtain ⟨it', hi', he⟩ := ha it hi
  exact ⟨it', h hi', he⟩

@[rocq_alias simuliris.stacked_borrows.steps_list.tagged_sublist_app]
theorem taggedSublist_app (l₁ l₂ k₁ k₂ : Stack)
    (hl : TaggedSublist l₁ l₂) (hk : TaggedSublist k₁ k₂) :
    TaggedSublist (l₁ ++ k₁) (l₂ ++ k₂) := by
  intro it hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨it', hi', he⟩ := hl it hi
    exact ⟨it', List.mem_append.mpr (.inl hi'), he⟩
  · obtain ⟨it', hi', he⟩ := hk it hi
    exact ⟨it', List.mem_append.mpr (.inr hi'), he⟩

@[rocq_alias simuliris.stacked_borrows.steps_list.remove_check_tagged_sublist]
theorem removeCheck_taggedSublist (cids : CallIdSet) (stk stk' : Stack) (idx : Nat)
    (h : removeCheck cids stk idx = some stk') : TaggedSublist stk' stk := by
  induction stk generalizing idx with
  | nil => cases idx <;> cases h; exact Std.Refl.refl _
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact Std.Refl.refl _
    | succ idx =>
      rw [removeCheck] at h
      split at h
      · exact taggedSublist_proper _ (List.subset_cons_of_subset it (List.Subset.refl _)) (ih idx h)
      · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check'_tagged_sublist]
theorem replaceCheck'_taggedSublist (cids : CallIdSet) (acc stk stk' : Stack)
    (h : replaceCheck' cids acc stk = some stk') : TaggedSublist stk' (acc ++ stk) := by
  induction stk generalizing acc with
  | nil => cases h; rw [List.append_nil]; exact Std.Refl.refl _
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      intro a ha
      obtain ⟨b, hb, ht, hp, hd⟩ := ih _ h a ha
      rcases List.mem_append.mp hb with hacc | hs
      · rcases List.mem_append.mp hacc with h' | h'
        · exact ⟨b, List.mem_append.mpr (.inl h'), ht, hp, hd⟩
        · obtain rfl := List.mem_singleton.mp h'
          exact ⟨it, List.mem_append.mpr (.inr List.mem_cons_self), ht, hp,
            fun hn => (hn (hd hn).symm).elim⟩
      · exact ⟨b, List.mem_append.mpr (.inr (List.mem_cons_of_mem it hs)), ht, hp, hd⟩
    · simpa only [List.append_assoc, List.singleton_append] using ih _ h

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check_tagged_sublist]
theorem replaceCheck_taggedSublist (cids : CallIdSet) (stk stk' : Stack)
    (h : replaceCheck cids stk = some stk') : TaggedSublist stk' stk :=
  replaceCheck'_taggedSublist cids [] stk stk' h

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_singleton]
theorem stackItemTaggedNoDup_singleton (it : Item) : StackItemTaggedNoDup [it] := by
  rw [StackItemTaggedNoDup, List.filter_cons]
  split <;> simp

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_cons_1]
theorem stackItemTaggedNoDup_cons_1 (it : Item) (stk : Stack)
    (h : StackItemTaggedNoDup (it :: stk)) : StackItemTaggedNoDup stk := by
  rw [StackItemTaggedNoDup, List.filter_cons] at h
  split at h
  · exact (List.nodup_cons.mp h).2
  · exact h

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_sublist]
theorem stackItemTaggedNoDup_sublist (stk₁ stk₂ : Stack) (hs : stk₁.Sublist stk₂)
    (h : StackItemTaggedNoDup stk₂) : StackItemTaggedNoDup stk₁ :=
  nodup_sublist _ _ ((filter_sublist IsTagged _ _ hs).map Item.tg) h

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check'_stack_item_tagged_NoDup]
theorem replaceCheck'_stackItemTaggedNoDup (cids : CallIdSet) (acc stk stk' : Stack)
    (h : replaceCheck' cids acc stk = some stk') (nd : StackItemTaggedNoDup (acc ++ stk)) :
    StackItemTaggedNoDup stk' := by
  induction stk generalizing acc with
  | nil => cases h; simpa using nd
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      apply ih _ h
      have he : IsTagged ⟨.disabled, it.tg, it.protector⟩ ↔ IsTagged it := Iff.rfl
      by_cases ht : IsTagged it <;>
        simpa only [StackItemTaggedNoDup, List.append_assoc, List.singleton_append,
          filter_app, List.filter_cons, decide_eq_true_eq, he, ht, ite_true,
          ite_false, List.map_append, List.map_cons] using nd
    · apply ih _ h
      simp only [List.append_assoc, List.singleton_append] at nd ⊢
      exact nd

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check'_stack_item_tagged_NoDup_2]
theorem replaceCheck'_stackItemTaggedNoDup_2 (cids : CallIdSet) (acc stk stk' stk₀ : Stack)
    (h : replaceCheck' cids acc stk = some stk') (nd : StackItemTaggedNoDup (acc ++ (stk ++ stk₀))) :
    StackItemTaggedNoDup (stk' ++ stk₀) := by
  induction stk generalizing acc with
  | nil => cases h; exact nd
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      apply ih _ h
      have he : IsTagged ⟨.disabled, it.tg, it.protector⟩ ↔ IsTagged it := Iff.rfl
      by_cases ht : IsTagged it <;>
        simpa only [StackItemTaggedNoDup, List.append_assoc, List.cons_append,
          List.nil_append, filter_app, List.filter_cons, decide_eq_true_eq, he, ht, ite_true,
          ite_false, List.map_append, List.map_cons] using nd
    · apply ih _ h
      simp only [List.append_assoc, List.cons_append] at nd ⊢
      exact nd

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check_stack_item_tagged_NoDup]
theorem replaceCheck_stackItemTaggedNoDup (cids : CallIdSet) (stk stk' : Stack)
    (h : replaceCheck cids stk = some stk') (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup stk' :=
  replaceCheck'_stackItemTaggedNoDup cids [] stk stk' h nd

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check_stack_item_tagged_NoDup_2]
theorem replaceCheck_stackItemTaggedNoDup_2 (cids : CallIdSet) (stk stk' stk₀ : Stack)
    (h : replaceCheck cids stk = some stk') (nd : StackItemTaggedNoDup (stk ++ stk₀)) :
    StackItemTaggedNoDup (stk' ++ stk₀) :=
  replaceCheck'_stackItemTaggedNoDup_2 cids [] stk stk' stk₀ h nd

@[rocq_alias simuliris.stacked_borrows.steps_list.replace_check'_acc_result]
theorem replaceCheck'_acc_result (cids : CallIdSet) (acc stk stk' : Stack)
    (h : replaceCheck' cids acc stk = some stk') : acc ⊆ stk' := by
  induction stk generalizing acc with
  | nil => cases h; exact List.Subset.refl _
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      exact fun _ hin => ih _ h (List.mem_append.mpr (.inl hin))
    · exact fun _ hin => ih _ h (List.mem_append.mpr (.inl hin))

@[rocq_alias simuliris.stacked_borrows.steps_list.remove_check_stack_item_tagged_NoDup]
theorem removeCheck_stackItemTaggedNoDup (cids : CallIdSet) (stk stk' : Stack) (idx : Nat)
    (h : removeCheck cids stk idx = some stk') (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup stk' := by
  induction stk generalizing idx with
  | nil => cases idx <;> cases h; exact nd
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact nd
    | succ idx =>
      rw [removeCheck] at h
      split at h
      · exact ih idx h (stackItemTaggedNoDup_cons_1 it stk nd)
      · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_list.remove_check_stack_item_tagged_NoDup_2]
theorem removeCheck_stackItemTaggedNoDup_2 (cids : CallIdSet) (stk stk' stk₀ : Stack) (idx : Nat)
    (h : removeCheck cids stk idx = some stk') (nd : StackItemTaggedNoDup (stk ++ stk₀)) :
    StackItemTaggedNoDup (stk' ++ stk₀) := by
  induction stk generalizing idx with
  | nil => cases idx <;> cases h; exact nd
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact nd
    | succ idx =>
      rw [removeCheck] at h
      split at h
      · exact ih idx h (stackItemTaggedNoDup_cons_1 it (stk ++ stk₀) nd)
      · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_list.remove_check_sublist]
theorem removeCheck_sublist (cids : CallIdSet) (stk : Stack) (idx : Nat) (stk' : Stack)
    (h : removeCheck cids stk idx = some stk') : stk'.Sublist stk := by
  induction stk generalizing idx with
  | nil => cases idx <;> cases h; exact .slnil
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact List.Sublist.refl _
    | succ idx =>
      rw [removeCheck] at h
      split at h
      · exact .cons it (ih idx h)
      · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_app]
theorem stackItemTaggedNoDup_app (stk₁ stk₂ : Stack) (h : StackItemTaggedNoDup (stk₁ ++ stk₂)) :
    StackItemTaggedNoDup stk₁ ∧ StackItemTaggedNoDup stk₂ := by
  rw [StackItemTaggedNoDup, filter_app, List.map_append, List.nodup_append] at h
  exact ⟨h.1, h.2.1⟩

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_proper]
theorem stackItemTaggedNoDup_proper {stk₁ stk₂ : Stack} (p : stk₁.Perm stk₂) :
    StackItemTaggedNoDup stk₁ ↔ StackItemTaggedNoDup stk₂ :=
  ((p.filter (fun it => decide (IsTagged it))).map Item.tg).nodup_iff

@[rocq_alias simuliris.stacked_borrows.steps_list.stack_item_tagged_NoDup_eq]
theorem stackItemTaggedNoDup_eq (stk : Stack) (it₁ it₂ : Item) (t : PtrId)
    (nd : StackItemTaggedNoDup stk) (h₁ : it₁ ∈ stk) (h₂ : it₂ ∈ stk)
    (he₁ : it₁.tg = .tagged t) (he₂ : it₂.tg = .tagged t) : it₁ = it₂ := by
  induction stk with
  | nil => contradiction
  | cons it stk ih =>
    have ih' := ih (stackItemTaggedNoDup_cons_1 _ _ nd)
    rcases List.mem_cons.mp h₁ with rfl | hin₁ <;> rcases List.mem_cons.mp h₂ with rfl | hin₂
    · rfl
    · have h := (stackItemTaggedNoDup_proper
        ((List.perm_cons_erase hin₂).cons it₁)).mp nd
      have ht₁ : IsTagged it₁ := by rw [IsTagged, he₁]; trivial
      have ht₂ : IsTagged it₂ := by rw [IsTagged, he₂]; trivial
      simp [StackItemTaggedNoDup, ht₁, ht₂, he₁, he₂] at h
    · have h := (stackItemTaggedNoDup_proper
        ((List.perm_cons_erase hin₁).cons it₂)).mp nd
      have ht₁ : IsTagged it₁ := by rw [IsTagged, he₁]; trivial
      have ht₂ : IsTagged it₂ := by rw [IsTagged, he₂]; trivial
      simp [StackItemTaggedNoDup, ht₁, ht₂, he₁, he₂] at h
    · exact ih' hin₁ hin₂

end Simuliris.StackedBorrows
