module

import Simuliris.TreeBorrows.TagProtectedLaws

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Instantiate the end-call update with the exact projected post-state
-- used in steps_refl_endcall.v at both uses of call_set_interp_remove.
theorem closeProtectedCall (c : CallId) (M : CallMap) (σ : State) (trs' : Trees)
    (Mtag : TagMap) (Mₜ : TaggedHeap) (hw : StateWf σ)
    (ha : treesAccessAllProtectedInitialized σ.scs c σ.strs = some trs')
    (hi : CallSetInterp (TagIsUnq Mtag Mₜ) M σ) :
    CallSetInterp (TagIsUnq Mtag Mₜ) (M.erase c) ⟨σ.shp, trs', σ.scs \ {c}, σ.snp, σ.snc⟩ :=
  callSetInterp_remove c M σ _ _ rfl rfl rfl rfl hw ha hi

-- An access on the protected tag itself may supply initialization.
example (tg : Tag) (l : Loc) (C : CallIdSet) (c : CallId) (trs trs' : Trees)
    (ps : LogicalProtector) (P : Tag → Loc → Prop)
    (hw : WfTrees trs) (ha : applyWithinTrees (memoryAccess .read C tg (l.2, 1)) l.1 trs = some trs')
    (hcall : CallIsActive c C) (hp : TagProtectedForNoinit False P c trs l tg ps) :
    TagProtectedFor P c trs' l tg ps := by
  apply tag_protected_preserved_by_access_init _ _ _ _ _ _ _ _ _ _ _ false _ _ hw ha hcall
  have h : (¬ (l.1 = l.1 ∧ tg = tg ∧ l.2 ≤ l.2 ∧ l.2 < l.2 + (1 : Nat))) = False := by
    apply propext
    constructor
    · exact fun hn => hn ⟨rfl, rfl, Int.le_refl _, (show ∀ a : Int, a < a + 1 from by omega) l.2⟩
    · exact False.elim
  rw [h]
  exact hp

#print axioms tag_protected_preserved_by_access_init
#print axioms tag_protected_preserved_by_delete
#print axioms tag_protected_preserved_by_create
#print axioms trees_access_many_preserve_tag_protected_for
#print axioms callSetInterp_mono
#print axioms closeProtectedCall

end Simuliris.TreeBorrows.Test
