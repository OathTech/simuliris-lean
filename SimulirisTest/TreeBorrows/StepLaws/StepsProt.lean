module

import Simuliris.TreeBorrows.StepLaws.StepsProt

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- Use protection only on the middle cell. The two outer entries survive.
theorem sourceMiddle (l : Loc) (t : Tag) (a b d y : Scalar) (π : ThreadId)
    (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet)
    (hp : CallSetIn M t (l +ₗ 1) (.ensuringAccess .strongly)) :
    ⊢ c @@ M -∗ t $$ᵏ .unq .act -∗ l ↦s∗[.unq .act]{t} [a,b,d] -∗
      (l ↦s∗[.unq .act]{t} [a,y,d] -∗ t $$ᵏ .unq .act -∗ c @@ M -∗
        sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place (l +ₗ 1) t 1) (.val [y])) π Ψ := by
  obtain ⟨L, hm, hl⟩ := hp
  refine source_write_protected_active _ _ _ _ _ _ _ _ _ _ _ L (by decide) ?_ rfl rfl ?_ hm
  · dsimp [writeRange, shiftLoc, Loc']
    rw [ite_eq_left (by omega), show ∀ z : Int, z + 1 - z = 1 by intro z; omega]
    rfl
  · intro off h
    have he : off = l.2 + 1 := by dsimp [Range'Contains, shiftLoc, Loc'] at h ⊢; omega
    subst off
    exact ⟨_, hl⟩

theorem targetMiddle (l : Loc) (t : Tag) (a b d : Scalar) (tk : TagKind)
    (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet) (ae : AccessEnsuring)
    (hp : CallSetIn M t (l +ₗ 1) (.ensuringAccess ae)) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ l ↦t∗[tk]{t} [a,b,d] -∗
      (l ↦t∗[tk]{t} [a,b,d] -∗ t $$ᵏ tk -∗ c @@ M -∗
        targetRed (Λ := borLang) (.val [b]) Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place (l +ₗ 1) t 1)) Ψ := by
  obtain ⟨L, hm, hl⟩ := hp
  refine target_copy_protected _ _ _ _ _ _ _ _ _ _ L (by decide) ?_ rfl ?_ hm
  · rw [readRange, show (l +ₗ 1).2 = l.2 + (↑(1 : Nat) : Int) from rfl, list_to_heaplet_nth]
    rfl
  · intro off h
    have he : off = l.2 + 1 := by dsimp [Range'Contains, shiftLoc, Loc'] at h ⊢; omega
    subst off
    exact ⟨_, hl⟩

#print axioms target_copy_protected
#print axioms source_copy_protected
#print axioms target_write_protected_active
#print axioms source_write_protected_active
#print axioms sourceMiddle
#print axioms targetMiddle

end Simuliris.TreeBorrows.Test
