module

public import Simuliris.TreeBorrows.ReadReadReorder.ReadReorder

namespace Simuliris.TreeBorrows.Test
open BorLang ReadReadReorder

-- The two locations may be identical. Only the two bindings must differ.
example (P : Prog) (l : Loc) (t t' : Tag) (n n' : Nat) (rest : Expr) :
    EventuallyEqual P
      (source (Ident.ofString "x") (Ident.ofString "y") l t n l t' n' rest)
      (target (Ident.ofString "x") (Ident.ofString "y") l t n l t' n' rest) :=
  read_reorder _ _ _ _ _ _ _ _ _ P (by decide)

public theorem swappedZeroReads (P : Prog) (σ : State) (hw : StateWf σ)
    (x y : Ident) (hne : x ≠ y) (l l' : Loc) (t t' : Tag) :
    NSteps P (target x y l t 0 l' t' 0 (.var x)) σ (.val []) σ 4 := by
  apply read_reorder_onesided x y l t 0 l' t' 0 (.var x) P σ hw hne
  refine ⟨.let_ (.named x) (.val []) (.let_ (.named y) (.copy (.place l' t' 0)) (.var x)), σ, ?_, ?_⟩
  · apply fill_prim_step (Λ := borLang) P [.let_ (.named x)
      (.let_ (.named y) (.copy (.place l' t' 0)) (.var x))] (.copy (.place l t 0)) σ (.val []) σ []
    apply base_prim_step
    exact BaseStep.headImpure _ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ rfl) (.zeroCopy _ _ _ _ rfl)
  refine ⟨.let_ (.named y) (.copy (.place l' t' 0)) (.val []), σ, ?_, ?_⟩
  · apply base_prim_step (Λ := borLang)
    refine BaseStep.headPure _ _ _ _ (.let_ _ _ _ _ rfl ?_)
    simp [subst', subst, hne]
  refine ⟨.let_ (.named y) (.val []) (.val []), σ, ?_, ?_⟩
  · apply fill_prim_step (Λ := borLang) P [.let_ (.named y) (.val [])]
      (.copy (.place l' t' 0)) σ (.val []) σ []
    apply base_prim_step
    exact BaseStep.headImpure _ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ rfl) (.zeroCopy _ _ _ _ rfl)
  refine ⟨_, _, ?_, rfl, rfl⟩
  apply base_prim_step (Λ := borLang)
  exact BaseStep.headPure _ _ _ _ (.let_ _ _ _ _ rfl rfl)

#print axioms subst_val_twice_exchange
#print axioms read_reorder_onesided
#print axioms read_example_no_termination
#print axioms read_reorder
#print axioms swappedZeroReads

end Simuliris.TreeBorrows.Test
