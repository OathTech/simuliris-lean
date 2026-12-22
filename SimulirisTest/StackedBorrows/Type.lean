module

import Simuliris.StackedBorrows.Type

namespace Simuliris.StackedBorrows.Test
open Ty

theorem referenceAfterTag (pk : PointerKind) (t : Ty) (ts : List Ty) (head : Ty) :
    (tsize head + 1, reference pk t) ∈
    subRefTypes (product [head, sum (reference pk t :: ts)]) :=
  sub_ref_types_product_further head _ t pk 1
    (sub_ref_types_product_first _ _ _ (sub_ref_types_sum_first _ _ _ 0
      (sub_ref_types_zero_elem_of pk t)))

example (t : Ty) (ts : List Ty) : (0, sum ts) ∉ subSumTypes (sum (t :: ts)) := by
  intro h
  have := congrArg List.length (sub_sum_types_sum_eq _ _ h)
  simp at this

example (pk : PointerKind) (t : Ty) : tsize (reference pk t) = 1 ∧
    isFreeze (reference pk (unsafeCell t)) := by simp [tsize.eq_2, isFreeze.eq_2]

example (t u : Ty) : decide (sum [t] = sum [u]) = true ↔ t = u := by simp

#print axioms list_nat_max_spec
#print axioms tsize_product_cons
#print axioms type_elim
#print axioms type_beq_correct
#print axioms type_countable
#print axioms sub_sum_types_ne
#print axioms sub_sum_types_product_further
#print axioms tnode_size_product_cons_lt
#print axioms sub_sum_types_elem_of_2
#print axioms sub_ref_types_sum_further
#print axioms referenceAfterTag

end Simuliris.StackedBorrows.Test
