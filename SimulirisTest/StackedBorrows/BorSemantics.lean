module

import Simuliris.StackedBorrows.BorSemantics

namespace Simuliris.StackedBorrows.Test

private def top : Item := ⟨.unique, .tagged 2, none⟩
private def bottom : Item := ⟨.unique, .tagged 1, none⟩

theorem readDisables (cs : CallIdSet) :
    access1 [top, bottom] .read (.tagged 1) cs =
      some (1, [⟨.disabled, .tagged 2, none⟩, bottom]) := rfl

theorem writePops (cs : CallIdSet) :
    access1 [top, bottom] .write (.tagged 1) cs = some (1, [bottom]) := rfl

example (cs : CallIdSet) :
    access1 [top, bottom] .write .untagged cs = none := rfl

example : itemInsertDedup [top, bottom] bottom 1 = [top, bottom] := rfl

theorem activeProtectorBlocks (cs : CallIdSet) (c : CallId) (hc : c ∈ cs) :
    access1 [⟨.unique, .tagged 2, some c⟩, bottom] .read (.tagged 1) cs = none := by
  have he : isActive cs c = true := decide_eq_true hc
  have hg : findGranting [⟨.unique, .tagged 2, some c⟩, bottom] .read (.tagged 1) =
      some (1, .unique) := rfl
  simp [access1, hg, replaceCheck, replaceCheck', checkProtector, he]

theorem visitsMiddle (l : Loc) :
    visitFreezeSensitive l (.product [.fixedSize 2, .unsafeCell (.fixedSize 3), .fixedSize 1])
      (fun acc p sz frozen => some (acc ++ [(p, sz, frozen)])) [] =
    some [(l, 2, true), (l +ₗ 2, 3, false), (l +ₗ 5, 1, true)] := by
  simp [visitFreezeSensitive, visitFreezeSensitive', visitLR, isFreeze.eq_5,
    isFreeze.eq_1, isFreeze.eq_3, unsafeAction, tsize.eq_1]

example (α : Stacks) (cs : CallIdSet) (n c : Nat) (l : Loc) (tg : Tag) :
    retag α n cs c l tg .default (.rawPtr .mutable) (.fixedSize 1) = some ((tg, α), n) := rfl

theorem failureExcluded {α α' : Stacks} {cs : CallIdSet} {l : Loc} {tg : Tag} {t : Ty}
    (n c : Nat) (hr : memoryRead α cs l tg (tsize t) = some α') :
    ¬ BorStep α cs n c (.failedCopy l tg t) α cs n c := by
  intro h
  cases h with
  | copyFail _ _ _ hn => rw [hn] at hr; contradiction

#print axioms readDisables
#print axioms writePops
#print axioms activeProtectorBlocks
#print axioms visitsMiddle
#print axioms tagValuesIncludedDec
#print axioms failureExcluded
#print axioms BorStep.retag

end Simuliris.StackedBorrows.Test
