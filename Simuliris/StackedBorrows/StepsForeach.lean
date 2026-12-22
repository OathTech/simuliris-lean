/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_foreach.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Defs

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Range initialization, traversals and lookup inside and outside a block. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open GMap
open Iris.Std (LawfulSet)

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_foldr']
theorem initMem_foldr' (l : Loc) (n : Nat) (h : Mem) (m : Nat) :
    initMem (l +ₗ m) n h =
      (List.range' m n).foldr (fun i hi => hi.insert (l +ₗ i) .poison) h := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [initMem, List.range'_succ, List.foldr_cons, shiftLoc_assoc, ← ih]
    simp

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_foldr]
theorem initMem_foldr (l : Loc) (n : Nat) (h : Mem) :
    initMem l n h =
      (List.range' 0 n).foldr (fun i hi => hi.insert (l +ₗ i) .poison) h := by
  rw [← initMem_foldr', Int.natCast_zero, shiftLoc_zero]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.free_mem_foldr']
theorem freeMem_foldr' (l : Loc) (n : Nat) (h : Mem) (m : Nat) :
    freeMem (l +ₗ m) n h =
      (List.range' m n).foldr (fun i hi => hi.erase (l +ₗ i)) h := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [freeMem, List.range'_succ, List.foldr_cons, shiftLoc_assoc, ← ih]
    simp

@[rocq_alias simuliris.stacked_borrows.steps_foreach.free_mem_foldr]
theorem freeMem_foldr (l : Loc) (n : Nat) (h : Mem) :
    freeMem l n h =
      (List.range' 0 n).foldr (fun i hi => hi.erase (l +ₗ i)) h := by
  rw [← freeMem_foldr', Int.natCast_zero, shiftLoc_zero]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_stacks_foldr']
theorem initStacks_foldr' (α : Stacks) (l : Loc) (n : Nat) (tg : Tag) (m : Nat) :
    initStacks α (l +ₗ m) n tg =
      (List.range' m n).foldr (fun i hi => hi.insert (l +ₗ i) (initStack tg)) α := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [initStacks, List.range'_succ, List.foldr_cons, shiftLoc_assoc, ← ih]
    simp

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_stacks_foldr]
theorem initStacks_foldr (α : Stacks) (l : Loc) (n : Nat) (tg : Tag) :
    initStacks α l n tg =
      (List.range' 0 n).foldr (fun i hi => hi.insert (l +ₗ i) (initStack tg)) α := by
  rw [← initStacks_foldr', Int.natCast_zero, shiftLoc_zero]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_dom']
theorem initMem_dom' (l : Loc) (n : Nat) (h : Mem) (m : Nat) :
    dom (initMem (l +ₗ m) n h) = dom h ∪ dom (initMem (l +ₗ m) n ∅) := by
  induction n generalizing h m with
  | zero =>
    rw [initMem, initMem, dom_empty]
    apply LawfulSet.ext
    intro p
    simp
  | succ n ih =>
    have he : l +ₗ m +ₗ 1 = l +ₗ m.succ := by rw [shiftLoc_assoc]; simp
    rw [initMem, initMem, dom_insert, dom_insert, he, ih]
    apply LawfulSet.ext
    intro p
    simp only [LawfulSet.mem_union, or_left_comm]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_dom]
theorem initMem_dom (l : Loc) (n : Nat) (h : Mem) :
    dom (initMem l n h) = dom h ∪ dom (initMem l n ∅) := by
  simpa only [shiftLoc_zero_nat] using initMem_dom' l n h 0

@[rocq_alias simuliris.stacked_borrows.steps_foreach.for_each_lookup]
theorem forEach_lookup (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack) (α' : Stacks)
    (h : forEach α l n false f = some α') :
    (∀ (i : Nat) stk, i < n → α[l +ₗ i]? = some stk →
      ∃ stk', α'[l +ₗ i]? = some stk' ∧ f stk = some stk') ∧
    (∀ (i : Nat) stk', i < n → α'[l +ₗ i]? = some stk' →
      ∃ stk, α[l +ₗ i]? = some stk ∧ f stk = some stk') ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → α'[l']? = α[l']?) := by
  induction n generalizing α with
  | zero =>
    cases h
    exact ⟨fun _ _ hi => by omega, fun _ _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [forEach] at h
    obtain ⟨s, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih (α.insert (l +ₗ n) s') h
    have high : ∀ j : Nat, j < n → l +ₗ n ≠ l +ₗ j :=
      fun j hj he => (Nat.ne_of_lt hj) (Int.ofNat_inj.mp (shiftLoc_inj l he)).symm
    refine ⟨?_, ?_, ?_⟩
    · intro i stk hi he
      by_cases eq : i = n
      · subst i
        rw [he] at hn
        cases hn
        exact ⟨s', by rw [ih₃ _ high, Std.ExtTreeMap.getElem?_insert_self], hf⟩
      · have lt : i < n := by omega
        apply ih₁ _ _ lt
        rwa [lookup_insert_ne (high i lt).symm]
    · intro i stk' hi he
      by_cases eq : i = n
      · subst i
        rw [ih₃ _ high, Std.ExtTreeMap.getElem?_insert_self] at he
        cases he
        exact ⟨s, hn, hf⟩
      · have lt : i < n := by omega
        obtain ⟨stk, hs, he'⟩ := ih₂ i stk' lt he
        rw [lookup_insert_ne (high i lt).symm] at hs
        exact ⟨stk, hs, he'⟩
    · intro l' ho
      rw [ih₃ _ (fun i hi => ho i (by omega)), lookup_insert_ne (ho n (by omega))]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.block_case]
theorem block_case (l l' : Loc) (n : Nat) :
    (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨ ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  by_cases he : l'.1 = l.1
  · by_cases hi : l.2 ≤ l'.2 ∧ l'.2 < l.2 + n
    · have eq : l' = l +ₗ (l'.2 - l.2).toNat := by
        refine Prod.ext ?_ ?_
        · exact he
        simp only [shiftLoc]
        omega
      exact .inr ⟨_, by omega, eq⟩
    · left
      intro i lt eq
      apply hi
      rw [eq]
      simp only [shiftLoc]
      omega
  · exact .inl fun _ _ h => he (by rw [h]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_foreach.for_each_lookup_case]
theorem forEach_lookup_case (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack)
    (α' : Stacks) (h : forEach α l n false f = some α') (l' : Loc) (stk stk' : Stack)
    (hs : α[l']? = some stk) (hs' : α'[l']? = some stk') :
    stk = stk' ∨ f stk = some stk' ∧ ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  obtain ⟨_, h₂, h₃⟩ := forEach_lookup α l n f α' h
  rcases block_case l l' n with ho | hi
  · rw [h₃ _ ho, hs] at hs'
    exact .inl (Option.some.inj hs')
  · refine .inr ⟨?_, hi⟩
    obtain ⟨i, lt, rfl⟩ := hi
    obtain ⟨stk₁, he, he'⟩ := h₂ i stk' lt hs'
    rw [hs] at he
    cases he
    exact he'

@[rocq_alias simuliris.stacked_borrows.steps_foreach.for_each_lookup_case_2]
theorem forEach_lookup_case_2 (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack)
    (α' : Stacks) (h : forEach α l n false f = some α') :
    (∀ i : Nat, i < n → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧ f stk = some stk') ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → α'[l']? = α[l']?) := by
  induction n generalizing α with
  | zero =>
    cases h
    exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [forEach] at h
    obtain ⟨s, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih₁, ih₂⟩ := ih (α.insert (l +ₗ n) s') h
    have high : ∀ j : Nat, j < n → l +ₗ n ≠ l +ₗ j :=
      fun j hj he => (Nat.ne_of_lt hj) (Int.ofNat_inj.mp (shiftLoc_inj l he)).symm
    constructor
    · intro i hi
      by_cases eq : i = n
      · subst i
        exact ⟨s, s', hn, by rw [ih₂ _ high, Std.ExtTreeMap.getElem?_insert_self], hf⟩
      · have lt : i < n := by omega
        obtain ⟨stk, stk', hs, he'⟩ := ih₁ i lt
        rw [lookup_insert_ne (high i lt).symm] at hs
        exact ⟨stk, stk', hs, he'⟩
    · intro l' ho
      rw [ih₂ _ (fun i hi => ho i (by omega)), lookup_insert_ne (ho n (by omega))]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.for_each_true_lookup_case_2]
theorem forEach_true_lookup_case_2 (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack)
    (α' : Stacks) (h : forEach α l n true f = some α') :
    (∀ i : Nat, i < n → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = none ∧ f stk = some stk') ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → α'[l']? = α[l']?) := by
  induction n generalizing α with
  | zero =>
    cases h
    exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [forEach] at h
    obtain ⟨s, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih₁, ih₂⟩ := ih (α.erase (l +ₗ n)) h
    have high : ∀ j : Nat, j < n → l +ₗ n ≠ l +ₗ j :=
      fun j hj he => (Nat.ne_of_lt hj) (Int.ofNat_inj.mp (shiftLoc_inj l he)).symm
    constructor
    · intro i hi
      by_cases eq : i = n
      · subst i
        exact ⟨s, s', hn, by rw [ih₂ _ high, Std.ExtTreeMap.getElem?_erase_self], hf⟩
      · have lt : i < n := by omega
        obtain ⟨stk, stk', hs, he'⟩ := ih₁ i lt
        rw [lookup_erase_ne (high i lt).symm] at hs
        exact ⟨stk, stk', hs, he'⟩
    · intro l' ho
      rw [ih₂ _ (fun i hi => ho i (by omega)), lookup_erase_ne (ho n (by omega))]

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_lookup]
theorem initMem_lookup (l : Loc) (n : Nat) (h : Mem) :
    (∀ i : Nat, i < n → (initMem l n h)[l +ₗ i]? = some .poison) ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → (initMem l n h)[l']? = h[l']?) := by
  induction n generalizing l h with
  | zero => exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (l +ₗ 1) h
    have shift (i : Nat) : l +ₗ i.succ = l +ₗ 1 +ₗ i := by
      rw [shiftLoc_assoc]
      congr 1
      omega
    rw [initMem]
    constructor
    · intro i hi
      cases i with
      | zero => rw [shiftLoc_zero_nat, Std.ExtTreeMap.getElem?_insert_self]
      | succ i =>
        rw [lookup_insert_ne, shift]
        · exact ih₁ i (by omega)
        · intro he
          have := shiftLoc_inj l (he.trans (shiftLoc_zero_nat l).symm)
          omega
    · intro l' ho
      rw [lookup_insert_ne (by simpa only [shiftLoc_zero_nat] using ho 0 (by omega))]
      apply ih₂
      intro j hj
      rw [← shift]
      exact ho _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_lookup_case]
theorem initMem_lookup_case (l : Loc) (n : Nat) (h : Mem) (l' : Loc) (s' : Scalar)
    (he : (initMem l n h)[l']? = some s') :
    h[l']? = some s' ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨
      ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  obtain ⟨_, h₂⟩ := initMem_lookup l n h
  rcases block_case l l' n with ho | hi
  · rw [h₂ _ ho] at he
    exact .inl ⟨he, ho⟩
  · exact .inr hi

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_mem_lookup_empty]
theorem initMem_lookup_empty (l : Loc) (n : Nat) (l' : Loc) (s' : Scalar)
    (he : (initMem l n ∅)[l']? = some s') : ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  rcases initMem_lookup_case _ _ _ _ _ he with ⟨h, _⟩ | hi
  · simp at h
  · exact hi

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_stacks_lookup]
theorem initStacks_lookup (α : Stacks) (l : Loc) (n : Nat) (t : Tag) :
    (∀ i : Nat, i < n → (initStacks α l n t)[l +ₗ i]? = some (initStack t)) ∧
    (∀ l' : Loc, (∀ i : Nat, i < n → l' ≠ l +ₗ i) → (initStacks α l n t)[l']? = α[l']?) := by
  induction n generalizing l α with
  | zero => exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih α (l +ₗ 1)
    have shift (i : Nat) : l +ₗ i.succ = l +ₗ 1 +ₗ i := by
      rw [shiftLoc_assoc]
      congr 1
      omega
    rw [initStacks]
    constructor
    · intro i hi
      cases i with
      | zero => rw [shiftLoc_zero_nat, Std.ExtTreeMap.getElem?_insert_self]
      | succ i =>
        rw [lookup_insert_ne, shift]
        · exact ih₁ i (by omega)
        · intro he
          have := shiftLoc_inj l (he.trans (shiftLoc_zero_nat l).symm)
          omega
    · intro l' ho
      rw [lookup_insert_ne (by simpa only [shiftLoc_zero_nat] using ho 0 (by omega))]
      apply ih₂
      intro j hj
      rw [← shift]
      exact ho _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_stacks_lookup_case]
theorem initStacks_lookup_case (α : Stacks) (l : Loc) (n : Nat) (t : Tag) (l' : Loc) (s' : Stack)
    (he : (initStacks α l n t)[l']? = some s') :
    α[l']? = some s' ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨
      ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  obtain ⟨_, h₂⟩ := initStacks_lookup α l n t
  rcases block_case l l' n with ho | hi
  · rw [h₂ _ ho] at he
    exact .inl ⟨he, ho⟩
  · exact .inr hi

@[rocq_alias simuliris.stacked_borrows.steps_foreach.init_stacks_lookup_case_2]
theorem initStacks_lookup_case_2 (α : Stacks) (l : Loc) (n : Nat) (t : Tag) (l' : Loc)
    (s' : Stack) (he : α[l']? = some s') :
    (initStacks α l n t)[l']? = some s' ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨
    ∃ i : Nat, i < n ∧ l' = l +ₗ i ∧ (initStacks α l n t)[l']? = some (initStack t) := by
  obtain ⟨h₁, h₂⟩ := initStacks_lookup α l n t
  rcases block_case l l' n with ho | ⟨i, hi, rfl⟩
  · exact .inl ⟨by rw [h₂ _ ho, he], ho⟩
  · exact .inr ⟨i, hi, rfl, h₁ i hi⟩

@[rocq_alias simuliris.stacked_borrows.steps_foreach.for_each_dom]
theorem forEach_dom (α : Stacks) (l : Loc) (n : Nat) (f : Stack → Option Stack) (α' : Stacks)
    (h : forEach α l n false f = some α') : dom α = dom α' := by
  induction n generalizing α with
  | zero => cases h; rfl
  | succ n ih =>
    rw [forEach] at h
    obtain ⟨s, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← ih (α.insert (l +ₗ n) s') h, ← partialMap_insert]
    exact (dom_map_insert_isSome (D := GSet Loc) α (l +ₗ n) s'
      (Option.isSome_iff_exists.mpr ⟨s, hn⟩)).symm

end Simuliris.StackedBorrows
