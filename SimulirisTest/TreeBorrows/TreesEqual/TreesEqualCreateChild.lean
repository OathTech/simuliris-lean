module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualCreateChild

namespace Simuliris.TreeBorrows.Test
open BorLang

-- The intermediate trees of steps_retag.v:87–94, before the read.
theorem retagChild {s t : State} {c : CallId} {b : Block} {old : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {ts : Trees}
    (hs : StateWf s) (ht : StateWf t) (hcs : s.scs = t.scs)
    (hp : s.snp = t.snp) (hn : s.snc = t.snc) (hc : c ∈ s.scs)
    (he : TreesEqual s.scs .forwards s.strs t.strs)
    (ho : TreesContain old s.strs b) (hx : ¬TreesContain s.snp s.strs b)
    (ha : applyWithinTrees (createChild s.scs old s.snp pk im rk c) b s.strs = some ts) :
    ∃ tt, applyWithinTrees (createChild t.scs old t.snp pk im rk c) b t.strs = some tt ∧
      TreesEqual s.scs .forwards ts tt ∧ TreesContain t.snp tt b ∧
      StateWf ⟨t.shp, tt, t.scs, t.snp.succ, t.snc⟩ := by
  obtain ⟨tt, ha', he'⟩ := trees_equal_create_child _ _ _ _ _ _ _ _ _ _ _ _ _
    hs.treeUnq ht.treeUnq hs.treeCompat (by rw [hp, hn]; exact ht.treeCompat)
    (hs.cidAgree _ hc) ho hx he ha
  rw [hcs, hp] at ha'
  have ho' := (trees_equal_same_tags _ _ _ _ _ _ he).mp ho
  have hx' := mt (trees_equal_same_tags _ _ _ _ _ b he).mpr hx
  rw [hp] at hx'
  obtain ⟨hw, hnew⟩ := retag_step_wf_inner ht ho' hx' (hcs ▸ hc) ha'
  exact ⟨tt, ha', he', hnew, hw⟩

#print axioms disabled_tag_create_child_irreversible
#print axioms rel_dec_equal_ParentChildIn_equiv_lift
#print axioms trees_equal_create_child
#print axioms retagChild

end Simuliris.TreeBorrows.Test
