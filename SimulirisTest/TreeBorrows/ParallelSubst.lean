module

import Simuliris.TreeBorrows.ParallelSubst

namespace Simuliris.TreeBorrows.Test
open GMap

theorem caseShadow (x : Ident) (l : Loc) (tg : Tag) (t : Nat) :
    substMap ((∅ : GMap Ident Result).insert x (.place l tg t))
      (.case_ (.var x) [.let_ (.named x) (.var x) (.var x), .var x]) =
    .case_ (.place l tg t) [.let_ (.named x) (.place l tg t) (.var x), .place l tg t] := by
  rw [substMap_singleton]
  simp [subst, substList, ofResult]

theorem nestedBranches (x y : Ident) :
    freeVars (.var y) ⊆ freeVars (.case_ (.var x) [.val [], .var y]) :=
  freeVars_case_2 _ _ _ (by simp)

example (x : Ident) (n : Nat) (im : InteriorMut) :
    substMap ((∅ : GMap Ident Result).insert x (.val []))
      (.retag (.var x) (.var x) .box im n .fnEntry) =
    .retag (.val []) (.val []) .box im n .fnEntry := by
  rw [substMap_singleton]
  simp [subst, ofResult]

#print axioms expr_ind
#print axioms substMap_subst
#print axioms subst_substMap
#print axioms substMap_substMap
#print axioms freeVars_case_2
#print axioms substMap_freeVars
#print axioms substMap_closed
#print axioms subst_freeVars
#print axioms freeVars_substMap
#print axioms caseShadow

end Simuliris.TreeBorrows.Test
