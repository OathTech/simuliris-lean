module

import Simuliris.StackedBorrows.Helpers

namespace Simuliris.StackedBorrows.Test
open Stdpp

example : @Std.IsPartialOrder (Option (Option Nat)) (sqLE _) := inferInstance

example : (some none : Option (Option Nat)) ⊑ some (some 5) := trivial

example : ¬ (some (some 5) : Option (Option Nat)) ⊑ some none := id

theorem firstGrant (P : Nat → Prop) [DecidablePred P] (s : List Nat)
    (no : ¬ P 1) (yes : P 2) : listFind P (1 :: 2 :: 2 :: s) = some (1, 2) := by
  apply (list_find_some_not_earlier ..).mpr
  refine ⟨rfl, yes, ?_⟩
  rintro (_|j) y hj hy
  · cases hy; exact no
  · omega

#print axioms foldr_gmap_insert_lookup_neq
#print axioms dom_map_insert_isSome
#print axioms option_sqsubseteq_po
#print axioms firstGrant
#print axioms nodup_sublist_proper
#print axioms reserve_lookup
#print axioms list_find_fmap
#print axioms omap_ext'
#print axioms repeat_lookup_lt_length

end Simuliris.StackedBorrows.Test
