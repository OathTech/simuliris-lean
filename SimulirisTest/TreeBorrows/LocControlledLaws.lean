module

import Simuliris.TreeBorrows.LocControlledLaws
import Simuliris.TreeBorrows.StepsProgress

namespace Simuliris.TreeBorrows.Test
open BorLang GMap

-- steps_prot.v:49–54 obtains a borrow transition before taking the copy.
theorem controlledCopy (P : Prog) (σ : State) (l : Loc) (v : Value) (tg : Tag) (tk : TagKind)
    (hw : StateWf σ) (hr : readMem l v.length σ.shp = some v) (hn : v.length ≠ 0)
    (hown : ∀ off, Range'Contains (l.2, v.length) off → BorStateOwn (l.1, off) tg tk σ) :
    ∃ σ', BaseStep P (.copy (.place l tg v.length)) σ (.val v) σ' [] := by
  obtain ⟨hc, trs', ha⟩ := bor_state_own_enables_read false _ _ _ _ _ hw hown hn
  exact ⟨_, copy_base_step' P σ l tg v.length v trs' hw hc hr ha⟩

-- steps_prot.v:211–223 combines a write with the physical domain facts.
theorem controlledWrite (P : Prog) (σ : State) (l : Loc) (v : Value) (tg : Tag) (it : Item)
    (hw : StateWf σ)
    (hown : ∀ off, Range'Contains (l.2, v.length) off → BorStateOwn (l.1, off) tg (.unq .act) σ)
    (hl : TreesLookup σ.strs l.1 tg it) (hp : ProtectorIsActive it.iprot σ.scs)
    (hd : ∀ n : Nat, n < v.length → l +ₗ n ∈ dom σ.shp) :
    ∃ σ', BaseStep P (.write (.place l tg v.length) (.val v)) σ (.val [.poison]) σ' [] := by
  obtain ⟨trs', ha⟩ := bor_state_own_unq_act_enables_write false _ _ _ _ _ hw hown hl hp
  obtain ⟨tr, htr, hit⟩ := hl
  have hc : TreesContain tg σ.strs l.1 := by
    rw [TreesContain, TreesAtBlock, htr]
    exact hit.1
  exact ⟨_, write_base_step' P σ l tg v.length v trs' rfl hd hc ha⟩

-- The unconstrained conclusion of invalidation admits both sorts.
section
variable (l : Loc) (sc : Scalar) (σ σ' : State) (z : Int) (n : Nat) (a t : Tag) (tk : TagKind)
    (ha : applyWithinTrees (memoryAccess .write σ.scs a (z, n)) l.1 σ.strs = some σ'.strs)
    (hs : σ.scs = σ'.scs) (hw : StateWf σ) (hin : z ≤ l.2 ∧ l.2 < z + n) (hne : a ≠ t)
    (hc : TreesContain a σ.strs l.1) (hlc : LocControlled l t tk sc σ) (hp : BorStatePre l t tk σ')

include ha hs hw hin hne hc hlc hp
theorem invalidPost : False :=
  loc_controlled_write_invalidates_others _ _ _ _ _ _ _ _ _ _ False ha hs hw rfl hin hne hc hlc hp

noncomputable def invalidPostData : Item :=
  loc_controlled_write_invalidates_others _ _ _ _ _ _ _ _ _ _ Item ha hs hw rfl hin hne hc hlc hp
end

#print axioms controlledCopy
#print axioms controlledWrite
#print axioms invalidPost
#print axioms invalidPostData
#print axioms loc_controlled_write_becomes_active
#print axioms loc_controlled_read_after_reborrow_creates
#print axioms loc_controlled_create_child_preserved_everywhere
#print axioms loc_controlled_read_preserved_everywhere
#print axioms loc_controlled_write_nonchildren_only_on_active_preserved
#print axioms protected_active_loc_does_not_survive_write_access
#print axioms loc_controlled_trees_access_all_protected_initialized
#print axioms source_only_read_pre_from_bor_state_own
#print axioms asymmetric_write_prot_pre_from_bor_state_own_unq
#print axioms bor_state_own_no_active_child

end Simuliris.TreeBorrows.Test
