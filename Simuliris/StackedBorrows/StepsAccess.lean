/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_access.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.StepsForeach
public import Simuliris.StackedBorrows.StepsList

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Stack access, range operations and deallocation. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open Stdpp GMap

@[rocq_alias simuliris.stacked_borrows.steps_access.access1_in_stack]
theorem access1_in_stack (stk : Stack) (kind : AccessKind) (t : Tag) (cids : CallIdSet)
    (n : Nat) (stk' : Stack) (h : access1 stk kind t cids = some (n, stk')) :
    ∃ it ∈ stk, it.tg = t ∧ it.perm ≠ .disabled := by
  rw [access1] at h
  obtain ⟨gip, hg, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, it⟩, hf, _⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨hi, ⟨gr, eq⟩, _⟩ := (list_find_some_not_earlier _ _ i it).mp hf
  refine ⟨it, List.mem_of_getElem? hi, eq, fun hd => ?_⟩
  rw [hd, grants] at gr
  contradiction

@[rocq_alias simuliris.stacked_borrows.steps_access.access1_tagged_sublist]
theorem access1_taggedSublist (stk : Stack) (kind : AccessKind) (bor : Tag) (cids : CallIdSet)
    (n : Nat) (stk' : Stack) (h : access1 stk kind bor cids = some (n, stk')) :
    TaggedSublist stk' stk := by
  rw [access1] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | read =>
    obtain ⟨s, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa only [List.take_append_drop] using
      taggedSublist_app s (stk.take i) (stk.drop i) _ (replaceCheck_taggedSublist _ _ _ he)
        (Std.Refl.refl _)
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa only [List.take_append_drop] using
      taggedSublist_app s (stk.take i) (stk.drop i) _ (removeCheck_taggedSublist _ _ _ _ he)
        (Std.Refl.refl _)

@[rocq_alias simuliris.stacked_borrows.steps_access.access1_non_empty]
theorem access1_non_empty (stk : Stack) (kind : AccessKind) (bor : Tag) (cids : CallIdSet)
    (n : Nat) (stk' : Stack) (h : access1 stk kind bor cids = some (n, stk')) :
    stk' ≠ [] := by
  rw [access1] at h
  obtain ⟨gip, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, it⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hi := ((list_find_some_not_earlier _ _ i it).mp hf).1
  have ne : stk.drop i ≠ [] := by
    intro he
    have h₀ : (stk.drop i)[0]? = some it := by rw [List.getElem?_drop, Nat.add_zero, hi]
    rw [he] at h₀
    contradiction
  cases kind with
  | read =>
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact fun hn => ne (List.append_eq_nil_iff.mp hn).2
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact fun hn => ne (List.append_eq_nil_iff.mp hn).2

@[rocq_alias simuliris.stacked_borrows.steps_access.for_each_access1]
theorem forEach_access1 (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (tg : Tag)
    (kind : AccessKind) (α' : Stacks) (h : forEach α l n false (fun stk => do
      let v ← access1 stk kind tg cids
      return v.2) = some α') :
    ∀ l' : Loc, ∀ stk', α'[l']? = some stk' →
      ∃ stk, α[l']? = some stk ∧ TaggedSublist stk' stk ∧ (stk ≠ [] → stk' ≠ []) := by
  obtain ⟨_, hi, ho⟩ := forEach_lookup _ _ _ _ _ h
  intro l' stk' he
  by_cases same : l'.1 = l.1
  · by_cases inside : l.2 ≤ l'.2 ∧ l'.2 < l.2 + n
    · have eq : l' = l +ₗ (l'.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc]
        omega
      obtain ⟨stk, hs, hf⟩ := hi (l'.2 - l.2).toNat stk' (by omega) (by rw [← eq, he])
      obtain ⟨⟨k, s⟩, ha, he'⟩ := Option.bind_eq_some_iff.mp hf
      cases he'
      exact ⟨stk, by rw [← eq] at hs; exact hs, access1_taggedSublist _ _ _ _ _ _ ha,
        fun _ => access1_non_empty _ _ _ _ _ _ ha⟩
    · refine ⟨stk', ?_, Std.Refl.refl _, id⟩
      rw [← ho l' ?_, he]
      intro i lt e
      apply inside
      rw [e]
      simp only [shiftLoc]
      omega
  · refine ⟨stk', ?_, Std.Refl.refl _, id⟩
    rw [← ho l' ?_, he]
    exact fun _ _ e => same (by rw [e]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_access.for_each_access1_non_empty]
theorem forEach_access1_non_empty (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (tg : Tag)
    (kind : AccessKind) (α' : Stacks) (h : forEach α l n false (fun stk => do
      let v ← access1 stk kind tg cids
      return v.2) = some α')
    (wf : WfNonEmpty α) : WfNonEmpty α' := by
  intro p s he
  obtain ⟨stk, hs, _, ne⟩ := forEach_access1 _ _ _ _ _ _ _ h p s he
  exact ne (wf _ _ hs)

@[rocq_alias simuliris.stacked_borrows.steps_access.access1_stack_item_tagged_NoDup]
theorem access1_stackItemTaggedNoDup (stk : Stack) (kind : AccessKind) (bor : Tag)
    (cids : CallIdSet) (n : Nat) (stk' : Stack)
    (h : access1 stk kind bor cids = some (n, stk')) (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup stk' := by
  rw [access1] at h
  obtain ⟨gip, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, it⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨_, _⟩ := (list_find_some_not_earlier _ _ i it).mp hf
  rw [← List.take_append_drop i stk] at nd
  cases kind with
  | read =>
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact replaceCheck_stackItemTaggedNoDup_2 _ _ _ _ hr nd
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact removeCheck_stackItemTaggedNoDup_2 _ _ _ _ _ hr nd

@[rocq_alias simuliris.stacked_borrows.steps_access.access1_read_eq]
theorem access1_read_eq (it₁ it₂ : Item) (stk : Stack) (tag : Tag) (t : PtrId) (cids : CallIdSet)
    (n : Nat) (stk' : Stack) (nd : StackItemTaggedNoDup stk)
    (acc : access1 stk .read tag cids = some (n, stk'))
    (in₁ : it₁ ∈ stk) (in₂ : it₂ ∈ stk') (enabled : it₂.perm ≠ .disabled)
    (eq₁ : it₁.tg = .tagged t) (eq₂ : it₂.tg = .tagged t) : it₁ = it₂ := by
  have _nd' := access1_stackItemTaggedNoDup _ _ _ _ _ _ acc nd
  rw [access1] at acc
  obtain ⟨⟨i, pm⟩, _, acc⟩ := Option.bind_eq_some_iff.mp acc
  obtain ⟨s, he, acc⟩ := Option.bind_eq_some_iff.mp acc
  cases acc
  have sub := replaceCheck_taggedSublist _ _ _ he
  rcases List.mem_append.mp in₂ with h | h
  · obtain ⟨it₃, h₃, et, ep, hp⟩ := sub _ h
    have same : it₃ = it₂ := by
      specialize hp enabled
      cases it₂
      cases it₃
      simp_all only
    subst it₃
    apply stackItemTaggedNoDup_eq _ _ _ _ nd in₁ _ eq₁ eq₂
    rw [← List.take_append_drop i stk]
    exact List.mem_append_left _ h₃
  · apply stackItemTaggedNoDup_eq _ _ _ _ nd in₁ _ eq₁ eq₂
    rw [← List.take_append_drop i stk]
    exact List.mem_append_right _ h

@[rocq_alias simuliris.stacked_borrows.steps_access.for_each_access1_stack_item]
theorem forEach_access1_stackItem (α : Stacks) (nxtc : CallId) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (n : Nat) (tg : Tag) (kind : AccessKind) (α' : Stacks)
    (acc : forEach α l n false (fun stk => do
      let v ← access1 stk kind tg cids
      return v.2) = some α')
    (wf : WfStacks α nxtp nxtc) : WfStacks α' nxtp nxtc := by
  intro l' stk' he
  obtain ⟨stk, hs, sub, _⟩ := forEach_access1 _ _ _ _ _ _ _ acc l' stk' he
  constructor
  · intro it hi
    obtain ⟨it', hi', ht, hp, _⟩ := sub it hi
    rw [ht, hp]
    exact (wf _ _ hs).1 _ hi'
  · rcases forEach_lookup_case _ _ _ _ _ acc _ _ _ hs he with rfl | ⟨hf, _⟩
    · exact (wf _ _ hs).2
    · obtain ⟨⟨i, s⟩, ha, hf⟩ := Option.bind_eq_some_iff.mp hf
      cases hf
      exact access1_stackItemTaggedNoDup _ _ _ _ _ _ ha (wf _ _ hs).2

/- Deallocation. -/

@[rocq_alias simuliris.stacked_borrows.steps_access.for_each_dealloc_lookup]
theorem forEach_dealloc_lookup (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack)
    (α' : Stacks) (h : forEach α l n true f = some α') :
    (∀ i : Nat, i < n → α'[l +ₗ i]? = none) ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → α'[l']? = α[l']?) := by
  induction n generalizing α with
  | zero =>
    cases h
    exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [forEach] at h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih₁, ih₂⟩ := ih (α.erase (l +ₗ n)) h
    constructor
    · intro i hi
      by_cases eq : i = n
      · subst i
        rw [ih₂ _ ?_, Std.ExtTreeMap.getElem?_erase_self]
        exact fun _ hj he => (Nat.ne_of_lt hj) (Int.ofNat_inj.mp (shiftLoc_inj l he)).symm
      · exact ih₁ i (by omega)
    · intro l' ho
      rw [ih₂ _ (fun i hi => ho i (by omega)), lookup_erase_ne (ho n (by omega))]

@[rocq_alias simuliris.stacked_borrows.steps_access.for_each_dealloc_lookup_Some]
theorem forEach_dealloc_lookup_Some (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack)
    (α' : Stacks) (h : forEach α l n true f = some α') :
    ∀ l' : Loc, ∀ stk', α'[l']? = some stk' →
      (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∧ α[l']? = some stk' := by
  obtain ⟨hi, ho⟩ := forEach_dealloc_lookup _ _ _ _ _ h
  intro p s he
  rcases block_case l p n with out | ⟨i, lt, rfl⟩
  · exact ⟨out, by rw [← ho _ out, he]⟩
  · rw [hi _ lt] at he
    contradiction

@[rocq_alias simuliris.stacked_borrows.steps_access.free_mem_lookup]
theorem freeMem_lookup (l : Loc) (n : Nat) (h : Mem) :
    (∀ i : Nat, i < n → (freeMem l n h)[l +ₗ i]? = none) ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → (freeMem l n h)[l']? = h[l']?) := by
  induction n generalizing l with
  | zero => exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    have shift (i : Nat) : l +ₗ i.succ = l +ₗ 1 +ₗ i := by
      rw [shiftLoc_assoc]
      congr 1
      omega
    rw [freeMem]
    constructor
    · intro i lt
      cases i with
      | zero => rw [shiftLoc_zero_nat, Std.ExtTreeMap.getElem?_erase_self]
      | succ i =>
        rw [lookup_erase_ne, shift]
        · exact (ih _).1 i (by omega)
        · intro he
          have := shiftLoc_inj l (he.trans (shiftLoc_zero_nat l).symm)
          omega
    · intro l' out
      rw [lookup_erase_ne (by simpa using out 0 (by omega))]
      apply (ih _).2
      intro i lt
      rw [← shift]
      exact out _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_access.free_mem_lookup_case]
theorem freeMem_lookup_case (l' l : Loc) (n : Nat) (h : Mem) :
    ((∀ i : Nat, i < n → l' ≠ l +ₗ i) ∧ (freeMem l n h)[l']? = h[l']?) ∨
    ∃ i : Nat, i < n ∧ l' = l +ₗ i ∧ (freeMem l n h)[l +ₗ i]? = none := by
  obtain ⟨hi, ho⟩ := freeMem_lookup l n h
  rcases block_case l l' n with out | ⟨i, lt, rfl⟩
  · exact .inl ⟨out, ho _ out⟩
  · exact .inr ⟨i, lt, rfl, hi _ lt⟩

@[rocq_alias simuliris.stacked_borrows.steps_access.free_mem_dom]
theorem freeMem_dom (l' l : Loc) (n : Nat) (h : Mem)
    (hd : l' ∈ dom (freeMem l n h)) :
    l' ∈ dom h ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∧ (freeMem l n h)[l']? = h[l']? := by
  obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hd)
  rcases freeMem_lookup_case l' l n h with ⟨out, eq⟩ | ⟨i, _, rfl, hn⟩
  · exact ⟨mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨v, eq.symm.trans he⟩), out, eq⟩
  · rw [he] at hn
    contradiction

@[rocq_alias simuliris.stacked_borrows.steps_access.memory_deallocated_delete']
theorem memoryDeallocated_delete' (α : Stacks) (cids : CallIdSet) (l : Loc) (bor : Tag) (n : Nat)
    (α' : Stacks) (m : Nat) (h : memoryDeallocated α cids (l +ₗ m) bor n = some α') :
    α' = (List.range' m n).foldr (fun i s => s.erase (l +ₗ i)) α := by
  induction n generalizing α with
  | zero => cases h; rfl
  | succ n ih =>
    rw [memoryDeallocated, forEach] at h
    obtain ⟨stk, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih (α.erase (l +ₗ m +ₗ n)) h]
    suffices ∀ k j : Nat, (List.range' j k).foldr (fun i s => s.erase (l +ₗ i))
        (α.erase (l +ₗ j +ₗ k)) =
        (List.range' j (k+1)).foldr (fun i s => s.erase (l +ₗ i)) α from this n m
    intro n m
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [List.range'_succ, List.range'_succ, List.foldr_cons, List.foldr_cons]
      have shift : l +ₗ m +ₗ (n+1 : Nat) = l +ₗ (m+1 : Nat) +ₗ n := by
        rw [shiftLoc_assoc, shiftLoc_assoc]
        congr 1
        omega
      rw [shift, ih]

@[rocq_alias simuliris.stacked_borrows.steps_access.memory_deallocated_delete]
theorem memoryDeallocated_delete (α : Stacks) (cids : CallIdSet) (l : Loc) (bor : Tag) (n : Nat)
    (α' : Stacks) (h : memoryDeallocated α cids l bor n = some α') :
    α' = (List.range' 0 n).foldr (fun i s => s.erase (l +ₗ i)) α :=
  memoryDeallocated_delete' _ cids _ bor _ _ _ (by rw [Int.natCast_zero, shiftLoc_zero]; exact h)

@[rocq_alias simuliris.stacked_borrows.steps_access.dealloc1_Some]
theorem dealloc1_Some (stk : Stack) (t : Tag) (cids : CallIdSet) (h : (dealloc1 stk t cids).isSome) :
    ∃ it ∈ stk, it.tg = t ∧ (∀ x ∈ stk, ¬ isActiveProtector cids x) ∧ grants it.perm .write := by
  obtain ⟨⟨⟩, h⟩ := Option.isSome_iff_exists.mp h
  rw [dealloc1] at h
  obtain ⟨gip, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, it⟩, hf, _⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨hi, ⟨gr, eq⟩, _⟩ := (list_find_some_not_earlier _ _ i it).mp hf
  split at h
  · contradiction
  · rename_i hn
    exact ⟨it, List.mem_of_getElem? hi, eq, (list_find_None _ _).mp hn, gr⟩

@[rocq_alias simuliris.stacked_borrows.steps_access.dealloc1_singleton_Some]
theorem dealloc1_singleton_Some (it : Item) (t : Tag) (cids : CallIdSet)
    (h : (dealloc1 [it] t cids).isSome) :
    it.tg = t ∧ ¬ isActiveProtector cids it ∧ grants it.perm .write := by
  obtain ⟨it', hi, eq, hn, gr⟩ := dealloc1_Some _ _ _ h
  obtain rfl := List.mem_singleton.mp hi
  exact ⟨eq, hn _ List.mem_cons_self, gr⟩

end Simuliris.StackedBorrows
