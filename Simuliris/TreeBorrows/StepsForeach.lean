/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/steps_foreach.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMapDom
public import Simuliris.TreeBorrows.Defs

/-! Range and block lookup for initialization, deletion and tree updates. -/

@[expose] public section

namespace Simuliris.TreeBorrows
open GMap
open Iris.Std (LawfulSet)

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_foldr']
theorem initMem_foldr' (l : Loc) (n : Nat) (h : Mem) (m : Nat) :
    initMem (l +ₗ m) n h =
      (List.range' m n).foldr (fun i hi => hi.insert (l +ₗ i) .poison) h := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [initMem, List.range'_succ, List.foldr_cons, shiftLoc_assoc, ← ih]
    simp

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_foldr]
theorem initMem_foldr (l : Loc) (n : Nat) (h : Mem) :
    initMem l n h =
      (List.range' 0 n).foldr (fun i hi => hi.insert (l +ₗ i) .poison) h := by
  rw [← initMem_foldr', Int.natCast_zero, shiftLoc_zero]

@[rocq_alias simuliris.tree_borrows.steps_foreach.free_mem_foldr']
theorem freeMem_foldr' (l : Loc) (n : Nat) (h : Mem) (m : Nat) :
    freeMem (l +ₗ m) n h =
      (List.range' m n).foldr (fun i hi => hi.erase (l +ₗ i)) h := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [freeMem, List.range'_succ, List.foldr_cons, shiftLoc_assoc, ← ih]
    simp

@[rocq_alias simuliris.tree_borrows.steps_foreach.free_mem_foldr]
theorem freeMem_foldr (l : Loc) (n : Nat) (h : Mem) :
    freeMem l n h =
      (List.range' 0 n).foldr (fun i hi => hi.erase (l +ₗ i)) h := by
  rw [← freeMem_foldr', Int.natCast_zero, shiftLoc_zero]

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_dom']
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

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_dom]
theorem initMem_dom (l : Loc) (n : Nat) (h : Mem) :
    dom (initMem l n h) = dom h ∪ dom (initMem l n ∅) := by
  simpa only [shiftLoc_zero_nat] using initMem_dom' l n h 0

@[rocq_alias simuliris.tree_borrows.steps_foreach.apply_within_trees_lookup]
theorem apply_within_trees_lookup (trs trs' : Trees) (blk : Block) (fn : Tree Item → Option (Tree Item))
    (h : applyWithinTrees fn blk trs = some trs') :
    (∃ tr tr', trs[blk]? = some tr ∧ trs'[blk]? = some tr' ∧ fn tr = some tr') ∧
    ∀ blk' : Block, blk ≠ blk' → trs[blk']? = trs'[blk']? := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨⟨t, t', hl, Std.ExtTreeMap.getElem?_insert_self, hr⟩,
    fun _ hne => (lookup_insert_ne hne.symm).symm⟩

@[rocq_alias simuliris.tree_borrows.steps_foreach.block_case]
theorem block_case (l l' : Loc) (n : Nat) :
    (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨ ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  change Block × Int at l l'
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

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup]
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

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_case]
theorem initMem_lookup_case (l : Loc) (n : Nat) (h : Mem) (l' : Loc) (s' : Scalar)
    (he : (initMem l n h)[l']? = some s') :
    h[l']? = some s' ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∨
      ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  obtain ⟨_, h₂⟩ := initMem_lookup l n h
  rcases block_case l l' n with ho | hi
  · rw [h₂ _ ho] at he
    exact .inl ⟨he, ho⟩
  · exact .inr hi

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_empty]
theorem initMem_lookup_empty (l : Loc) (n : Nat) (l' : Loc) (s' : Scalar)
    (he : (initMem l n ∅)[l']? = some s') : ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  rcases initMem_lookup_case _ _ _ _ _ he with ⟨h, _⟩ | hi
  · simp at h
  · exact hi

@[rocq_alias simuliris.tree_borrows.steps_foreach.extend_trees_lookup]
theorem extend_trees_lookup (trs : Trees) (tg : Tag) (off : Int) (sz : Nat) (blk : Block) :
    (extendTrees tg blk off sz trs)[blk]? = some (initTree tg off sz) :=
  Std.ExtTreeMap.getElem?_insert_self

@[rocq_alias simuliris.tree_borrows.steps_foreach.extend_trees_lookup_ne]
theorem extend_trees_lookup_ne (trs : Trees) (tg : Tag) (off : Int) (sz : Nat) (blk blk' : Block)
    (hne : blk ≠ blk') : (extendTrees tg blk off sz trs)[blk']? = trs[blk']? :=
  lookup_insert_ne hne.symm

@[rocq_alias simuliris.tree_borrows.steps_foreach.free_mem_lookup]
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

@[rocq_alias simuliris.tree_borrows.steps_foreach.free_mem_lookup_case]
theorem freeMem_lookup_case (l' l : Loc) (n : Nat) (h : Mem) :
    ((∀ i : Nat, i < n → l' ≠ l +ₗ i) ∧ (freeMem l n h)[l']? = h[l']?) ∨
    ∃ i : Nat, i < n ∧ l' = l +ₗ i ∧ (freeMem l n h)[l +ₗ i]? = none := by
  obtain ⟨hi, ho⟩ := freeMem_lookup l n h
  rcases block_case l l' n with out | ⟨i, lt, rfl⟩
  · exact .inl ⟨out, ho _ out⟩
  · exact .inr ⟨i, lt, rfl, hi _ lt⟩

@[rocq_alias simuliris.tree_borrows.steps_foreach.free_mem_dom_inv]
theorem freeMem_dom_inv (l' l : Loc) (n : Nat) (h : Mem)
    (hd : l' ∈ dom (freeMem l n h)) :
    l' ∈ dom h ∧ (∀ i : Nat, i < n → l' ≠ l +ₗ i) ∧ (freeMem l n h)[l']? = h[l']? := by
  obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hd)
  rcases freeMem_lookup_case l' l n h with ⟨out, eq⟩ | ⟨i, _, rfl, hn⟩
  · exact ⟨mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨v, eq.symm.trans he⟩), out, eq⟩
  · rw [he] at hn
    contradiction

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_fresh_poison]
theorem initMem_lookup_fresh_poison (blk : Block) (off : Int) (n : Nat) (h : Mem)
    (hin : 0 ≤ off ∧ off < n) : (initMem (blk, 0) n h)[(blk, off)]? = some .poison := by
  have hi := (initMem_lookup (blk, 0) n h).1 off.toNat (by omega)
  simpa [shiftLoc, Int.toNat_of_nonneg hin.1] using hi

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_fresh_None]
theorem initMem_lookup_fresh_None (blk : Block) (off : Int) (n : Nat) (h : Mem)
    (hf : ∀ z : Int, (blk, z) ∉ dom h) (ho : off < 0 ∨ (n : Int) ≤ off) :
    (initMem (blk, 0) n h)[(blk, off)]? = none := by
  rw [(initMem_lookup (blk, 0) n h).2 (blk, off)]
  · exact Option.not_isSome_iff_eq_none.mp (mt mem_dom.mpr (hf off))
  · intro i hi he
    have : off = 0 + (i : Int) := (Prod.mk.inj he).2
    omega

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_fresh_old]
theorem initMem_lookup_fresh_old (blk blk' : Block) (off : Int) (n : Nat) (h : Mem)
    (hf : blk ≠ blk') : (initMem (blk, 0) n h)[(blk', off)]? = h[(blk', off)]? :=
  (initMem_lookup (blk, 0) n h).2 _ fun _ _ he => hf (Prod.mk.inj he).1.symm

@[rocq_alias simuliris.tree_borrows.steps_foreach.init_mem_lookup_fresh_inv]
theorem initMem_lookup_fresh_inv (blk blk' : Block) (off : Int) (n : Nat) (h : Mem) (k : Option Scalar)
    (hf : ∀ z : Int, (blk, z) ∉ dom h) (hi : (initMem (blk, 0) n h)[(blk', off)]? = k) :
    (k = some .poison ∧ blk = blk' ∧ 0 ≤ off ∧ off < n) ∨
    (k = none ∧ blk = blk' ∧ (off < 0 ∨ (n : Int) ≤ off)) ∨
    (k = h[(blk', off)]? ∧ blk ≠ blk') := by
  subst k
  by_cases he : blk = blk'
  · subst blk'
    by_cases hp : 0 ≤ off
    · by_cases hl : off < n
      · exact .inl ⟨initMem_lookup_fresh_poison _ _ _ _ ⟨hp, hl⟩, rfl, hp, hl⟩
      · exact .inr (.inl ⟨initMem_lookup_fresh_None _ _ _ _ hf (by omega), rfl, by omega⟩)
    · exact .inr (.inl ⟨initMem_lookup_fresh_None _ _ _ _ hf (by omega), rfl, by omega⟩)
  · exact .inr (.inr ⟨initMem_lookup_fresh_old _ _ _ _ _ he, he⟩)

end Simuliris.TreeBorrows
