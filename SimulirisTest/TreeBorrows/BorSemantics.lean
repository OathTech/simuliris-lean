module

import Simuliris.TreeBorrows.BorSemantics
meta import Simuliris.TreeBorrows.BorSemantics
meta import Simuliris.Std.FoldOrder
meta import Simuliris.Std.FiniteMapFold

namespace Simuliris.TreeBorrows.Test

-- A foreign write can disable a protected permission only while it is lazy.
example (fr : ForeignRelPos) (i : PermInit) :
    applyAccessPerm .write (.foreign fr) true ⟨i, .active⟩ = some ⟨i, .disabled⟩ ↔ i = .lazy := by
  rw [applyAccessPerm_eq_some_iff]
  cases i <;> simp [applyAccessPermInner, mostInit, requiresInit]

-- Rocq's Local Definitions are still transparent when qualified.
example : relDec BorSemantics.withThreeChildren 4 1 = .child (.strict .furtherAway) := rfl

private def firstActions : GMap Int AccessKind :=
  ((((∅ : GMap Int AccessKind).insert 1 .read).insert 0 .write).insert 3 .read).insert (-2) .write

private def secondActions : GMap Int AccessKind :=
  ((∅ : GMap Int AccessKind).insert 3 .read).insert (-2) .read

private def positions (m : GMap Int AccessKind) : List Int :=
  mapFold (fun k _ xs => k :: xs) [] m

#guard positions firstActions == [-2, 3, 1, 0]

private def actions : GSet (Tag × GMap Int AccessKind) :=
  {(1, firstActions), (2, secondActions), (1, secondActions), (5, firstActions), (3, secondActions)}

-- Two different maps have tag 1. The order depends on both halves of the pair.
#guard setFold (fun x xs => (x.1, positions x.2) :: xs) [] actions ==
    [(2, [-2, 3]), (5, [-2, 3, 1, 0]), (1, [-2, 3]), (1, [-2, 3, 1, 0]), (3, [-2, 3])]

-- Nested map codes are injective, even for several actions on the same tag.
theorem actionCode_injective :
    Function.Injective (Stdpp.FoldCode.code (K := Tag × GMap Int AccessKind)) :=
  Stdpp.FoldCode.code_inj

open Stdpp.FoldCode in
theorem endCallOrder (s : GSet (Tag × GMap Int AccessKind)) :
    ∃ xs, s.toList.Perm xs ∧ Traversal (xs.map code) ∧
      ∀ (f : Tag × GMap Int AccessKind → Option (Tree Item) → Option (Tree Item)) b,
        setFold f b s = xs.foldr f b := by
  have hp := (perm code s.toList).symm
  have ht := set_entries_traversal s
  exact ⟨_, hp, ht, fun f b => setFold_eq_of_traversal f b s hp ht⟩

theorem rangeOutside (m : Permissions) (fn : Option LazyPermission → LazyPermission)
    (z : Int) (sz : Nat) :
    (memApplyRange'Defined fn (z, sz) m)[z + sz]? = m[z + sz]? := by
  have h := mem_apply_range'_defined_spec fn (z, sz) (z + sz) m _ rfl
  rw [ite_eq_right (show ¬Range'Contains (z, sz) (z + sz) by simp [Range'Contains])] at h
  exact h

example : applyAccessPerm .read (.foreign .cousin) true ⟨.init, .active⟩ = none := rfl

example : applyAccessPerm .read (.foreign .cousin) true ⟨.lazy, .active⟩ =
    some ⟨.lazy, .disabled⟩ := rfl

example : applyAccessPerm .write (.child .this) false ⟨.lazy, .reserved .conflicted⟩ =
    some ⟨.init, .active⟩ := rfl

example : applyAccessPerm .write (.child .this) true ⟨.lazy, .reserved .conflicted⟩ = none := rfl

example : Reach (.reserved .activable) .disabled := by
  apply (reach_correct _ _).mpr
  repeat' witness_reach_solve

example (t t' : Tag) : relDec .empty t t' = .child .this := by
  have h (a b : Tag) : ParentChildIn a b .empty := .inr True.intro
  simp [relDec, h]

theorem emptyCopyWrite (blk : Block) (tg : Tag) (z : Int) (v : Value) :
    BorSteps ∅ ∅ 0 0 [.copy blk tg (z, 0) v, .write blk tg (z, 0) v] ∅ ∅ 0 0 :=
  .more _ _ _ _ _ _ _ _ _ _ (.zeroCopy _ _ _ _ rfl)
    (.more _ _ _ _ _ _ _ _ _ _ (.zeroWrite _ _ _ _ rfl) .done)

#print axioms Stdpp.FoldCode.fold_node
#print axioms Stdpp.FoldCode.enumerate_eq_of_traversal
#print axioms Stdpp.FoldCode.enumerate_traversal
#print axioms map_entries_traversal
#print axioms mapFold_eq_of_traversal
#print axioms actionCode_injective
#print axioms endCallOrder
#print axioms map_fold_weak_ind
#print axioms set_fold_ind
#print axioms mem_apply_range'_spec
#print axioms mem_apply_range'_defined_lookup_Some
#print axioms rangeOutside
#print axioms rel_dec_flip
#print axioms protector_is_active_matches_witness
#print axioms maybe_non_children_only_effect_or_nop_strong
#print axioms reach_correct
#print axioms reach_transitive
#print axioms applyAccessPerm_eq_some_iff
#print axioms apply_access_idempotent
#print axioms trees_at_block_char
#print axioms treesAccessAllProtectedInitialized
#print axioms emptyCopyWrite

end Simuliris.TreeBorrows.Test
