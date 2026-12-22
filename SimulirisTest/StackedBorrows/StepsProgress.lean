module

import Simuliris.StackedBorrows.StepsProgress

namespace Simuliris.StackedBorrows.Test
open BorLang

theorem retagPreserves (P : Prog) (σ : State) (l : Loc) (c : CallId) (otg : Tag)
    (pk : PointerKind) (T : Ty) (k : RetagKind) (active : c ∈ σ.scs)
    (valid : ValidBlock σ.sst σ.scs l otg pk T) (wf : StateWf σ) :
    ∃ t σ', BaseStep P (.retag sb(#[.ptr l otg]) sb(#[.callId c]) pk T k) σ
      sb(#[.ptr l t]) σ' [] ∧ StateWf σ' := by
  obtain ⟨t, α, p, _, hs⟩ := retag_base_step P σ l c otg pk T k active valid wf
  exact ⟨t, ⟨σ.shp, α, σ.scs, p, σ.snc⟩, hs, base_step_wf P σ _ _ _ _ hs wf⟩

theorem readAfterWrite (h : Mem) (l : Loc) (v : Value) :
    readMem l v.length (writeMem l v h) = some v :=
  readMem_values' l v.length _ v rfl (writeMem_lookup l v h).1

example (t : Tag) (cs : CallIdSet) :
    Access1ReadPre cs [⟨.sharedReadOnly, t, none⟩] t :=
  ⟨0, _, rfl, rfl, by simp, fun _ _ lt => by omega⟩

example (t : Tag) (cs : CallIdSet) :
    ¬ Access1WritePre cs [⟨.sharedReadOnly, t, none⟩] t := by
  rintro ⟨i, it, hi, _, nr, _⟩
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hi)
  exact nr rfl

#print axioms alloc_base_step
#print axioms dealloc_base_step
#print axioms readMem_is_Some'
#print axioms readMem_values
#print axioms readAfterWrite
#print axioms access1_is_Some
#print axioms copy_base_step
#print axioms failedCopy_base_step'
#print axioms write_base_step
#print axioms visitFreezeSensitive_is_Some'
#print axioms visitFreezeSensitive_is_freeze
#print axioms grant_is_Some
#print axioms reborrow_is_freeze_lookup
#print axioms retag_base_step
#print axioms retagPreserves

end Simuliris.StackedBorrows.Test
