module

import Simuliris.TreeBorrows.EarlyProofmode
import Simuliris.TreeBorrows.StepLaws.StepsRetag

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)
open scoped SimProof

-- The continuation of log_rel_retag in refl.v:367–369. The source argument
-- of retag uses ot even though the related value carries os.
theorem retagResult (n : Nat) (l r : Loc) (ot os : Tag) (c : CallId) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (π : ThreadId) :
    ⊢ valueRel [.ptr l ot] [.ptr r os] -∗
      simV rrel π (.retag (.val [.ptr l ot]) (.val [.callId c]) pk im n rk)
        (.retag (.val [.ptr r ot]) (.val [.callId c]) pk im n rk) := by
  iintro Hv
  to_sim
  iapply sim_retag_public n l r ot os c pk im rk π _ $$ Hv
  iintro %t Ht
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iexact Ht

-- A one-element reborrow, as in protected/mutable_reorder_read_up.v:74–78.
theorem protectOne (l : Loc) (ot : Tag) (c : CallId) (M : CallSet)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ scRel (.ptr l ot) (.ptr l ot) -∗ c @@ M -∗
      (∀ nt a b, c @@ (M.insert nt (Std.ExtTreeMap.insert ∅ l (.ensuringAccess .strongly))) -∗
        scRel a b -∗ nt $$ᵏ (.unq .res) -∗
        l ↦t∗[.unq .res]{nt} [a] -∗ l ↦s∗[.unq .res]{nt} [b] -∗
        simE Φ π (.val [.ptr l nt]) (.val [.ptr l nt])) -∗
      simE Φ π (.retag (.val [.ptr l ot]) (.val [.callId c]) .mutRef .tyFrz 1 .fnEntry)
        (.retag (.val [.ptr l ot]) (.val [.callId c]) .mutRef .tyFrz 1 .fnEntry) := by
  iintro Hr Hc Hsim
  iapply sim_retag_fnentry 1 l l ot c .mutRef .tyFrz (.unq .res) M π Φ rfl $$ Hr Hc
  iintro %nt %v %w %_ %hv %hw Hc Hv Ht Hpt Hps
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hv
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw
  rw [seqLocMap, seqLocMap, shiftLoc_zero_nat,
    show pointerKindToAccessEnsuring .mutRef = .strongly from rfl,
    (valueRel_singleton a b).to_eq]
  iapply Hsim $$ %nt %a %b Hc Hv Ht Hpt Hps

#print axioms tree_access_succeeds_heap_value
#print axioms sim_retag_default
#print axioms seq_loc_set_elem
#print axioms sim_retag_fnentry
#print axioms sim_retag_public
#print axioms retagResult
#print axioms protectOne

end Simuliris.TreeBorrows.Test
