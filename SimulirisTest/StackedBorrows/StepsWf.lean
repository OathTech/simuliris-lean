module

import Simuliris.StackedBorrows.StepsWf

namespace Simuliris.StackedBorrows.Test
open BorLang

theorem wellFormedInContext (P : Prog) (e e' : Expr) (σ σ' : State) (efs : List Expr)
    (step : PrimStep (Λ := borLang) P e σ e' σ' efs) (wf : StateWf σ) :
    StateWf σ' := by
  obtain ⟨_, u, v, _, _, h⟩ := prim_step_inv (Λ := borLang) _ _ _ _ _ _ step
  exact base_step_wf P σ σ' u v efs h wf

theorem zeroSizedAlloc (P : Prog) (σ : State) (wf : StateWf σ) :
    StateWf { σ with snp := σ.snp.succ } := by
  have hs : BaseStep P (.alloc (.fixedSize 0)) σ
      (.place (freshBlock σ.shp, 0) (.tagged σ.snp) (.fixedSize 0)) {σ with snp := σ.snp.succ} [] := by
    have h := BaseStep.headImpure (P := P) σ _ _ _ _ _ _ _ _ _
      (.alloc (.tagged σ.snp) (.fixedSize 0)) (.alloc _ _)
    simpa only [tsize.eq_1, initStacks, initMem] using h
  exact base_step_wf _ _ _ _ _ _ hs wf

example (α : Stacks) (l : Loc) (n : Nat) : TagFresh .untagged α l n := trivial

#print axioms wf_init_state
#print axioms alloc_step_wf
#print axioms dealloc_step_wf
#print axioms writeMem_lookup_case
#print axioms TaggedSublist.tagFreshStack
#print axioms access1_tagFreshStack
#print axioms grant_stackItemTaggedNoDup
#print axioms visitFreezeSensitive'_offsets
#print axioms visitFreezeSensitive_stacks_unchanged
#print axioms visitFreezeSensitive_wf_stack
#print axioms retagRef_wf_stack
#print axioms retag_step_wf
#print axioms base_step_wf
#print axioms wellFormedInContext
#print axioms zeroSizedAlloc

end Simuliris.StackedBorrows.Test
