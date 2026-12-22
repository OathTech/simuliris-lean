module

import Simuliris.StackedBorrows.StepsList

namespace Simuliris.StackedBorrows.Test

example (stk : Stack) (it : Item) (t : Nat) (h : StackItemTaggedNoDup stk)
    (hi : it ∈ stk) (ht : it.tg = .tagged t) (jt : Item) (hj : jt ∈ stk)
    (he : jt.tg = .tagged t) : it.protector = jt.protector :=
  congrArg Item.protector (stackItemTaggedNoDup_eq stk it jt t h hi hj ht he)

theorem bothPhases (cs : CallIdSet) (stk mid out : Stack) (i : Nat)
    (hd : replaceCheck cs stk = some mid) (hp : removeCheck cs mid i = some out)
    (h : StackItemTaggedNoDup stk) : TaggedSublist out stk ∧ StackItemTaggedNoDup out :=
  ⟨Trans.trans (removeCheck_taggedSublist _ _ _ _ hp) (replaceCheck_taggedSublist _ _ _ hd),
    removeCheck_stackItemTaggedNoDup _ _ _ _ hp (replaceCheck_stackItemTaggedNoDup _ _ _ hd h)⟩

#print axioms taggedSublistPreorder
#print axioms replaceCheck'_acc_result
#print axioms replaceCheck_stackItemTaggedNoDup_2
#print axioms removeCheck_stackItemTaggedNoDup_2
#print axioms stackItemTaggedNoDup_eq
#print axioms bothPhases

end Simuliris.StackedBorrows.Test
