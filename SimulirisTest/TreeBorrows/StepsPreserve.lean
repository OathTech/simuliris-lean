module

import Simuliris.TreeBorrows.StepsPreserve

namespace Simuliris.TreeBorrows.Test

private theorem postOnPath {tr tr' : Tree Item} {cids : CallIdSet} {tg ancestor : Tag}
    {pre : Item} {z : Int} {r : Range'} {k : AccessKind}
    (he : TreeContains ancestor tr) (hd : TreeItemDetermined ancestor pre tr)
    (ha : TreeContains tg tr) (h : memoryAccess k cids tg r tr = some tr')
    (hr : ParentChildIn ancestor tg tr) (hz : Range'Contains r z) :
    ∃ post, TreeContains ancestor tr' ∧ TreeItemDetermined ancestor post tr' ∧
      (itemLazyPermAtLoc post z).initialized = .init := by
  obtain ⟨post, _, he', hd'⟩ := apply_access_spec_per_node (fn := applyAccessPerm k)
    (cids := cids) (r := r) (accessTag := tg) he hd h
  exact ⟨post, he', hd', memory_access_child_produces_perminit he hd ha h hr hz hd' rfl rfl⟩

#print axioms access_same_rel_dec
#print axioms insertion_minimal_tags
#print axioms apply_access_spec_per_node
#print axioms memory_access_preserves_backward_reach
#print axioms memory_access_preserves_forward_unreach
#print axioms memory_access_preserves_protected_freeze_like
#print axioms memory_access_preserves_perminit
#print axioms memory_access_protected_initialized_preserves_active
#print axioms memory_access_protected_initialized_preserves_nondis
#print axioms postOnPath

end Simuliris.TreeBorrows.Test
