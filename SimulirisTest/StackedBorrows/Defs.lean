module

import Simuliris.StackedBorrows.Defs

namespace Simuliris.StackedBorrows.Test
open BorLang

-- The initial state has an active call. It differs from the default record.
example : (0 : CallId) ∈ initState.scs := Iris.Std.mem_singleton.mpr rfl

theorem domainAgreement (s : State) (h : StateWf s) (l : Loc) :
    s.shp[l]?.isSome ↔ s.sst[l]?.isSome := by
  rw [← GMap.mem_dom, ← GMap.mem_dom, h.dom]

example : StackItemTaggedNoDup [⟨.unique, .untagged, none⟩, ⟨.unique, .untagged, none⟩] :=
  List.nodup_nil

example (t : PtrId) : activeSRO [⟨.sharedReadOnly, .untagged, none⟩,
    ⟨.sharedReadOnly, .tagged t, none⟩, ⟨.unique, .tagged (t+1), none⟩,
    ⟨.sharedReadOnly, .tagged (t+2), none⟩] = {t} ∪ (∅ : GSet PtrId) := rfl

#print axioms domainAgreement
#print axioms activeSRO
#print axioms stateUpdCalls

end Simuliris.StackedBorrows.Test
