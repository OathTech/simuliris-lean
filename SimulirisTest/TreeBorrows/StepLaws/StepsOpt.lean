module

import Simuliris.TreeBorrows.StepLaws.StepsOpt

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)
open Stdpp GMap

-- The publish/unprotect pair at protected/mutable_reorder_read_up.v:107–109.
theorem publishReserved (l : Loc) (t : Tag) (s u : Value) (c : CallId) (M : CallSet)
    (L : GMap Loc LogicalProtector) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₜ eₛ : Expr) (hl : M[t]? = some L) :
    ⊢ l ↦t∗[.unq .res]{t} u -∗ l ↦s∗[.unq .res]{t} s -∗ t $$ᵏ (.unq .res) -∗ c @@ M -∗
      (c @@ (M.erase t) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Ht Hs Htk Hcall Hsim
  iapply sim_make_unique_public l t .res s u π Φ eₜ eₛ c M L hl $$ Ht Hs Htk Hcall []
  · iintro %he
    cases he
  iintro Hpub Hcall
  iapply sim_protected_unprotect_public _ (fmap filterUnqWeak L) c t π Φ eₜ eₛ
    (Std.ExtTreeMap.getElem?_insert_self) $$ Hcall Hpub
  rw [GMap.erase_insert]
  iexact Hsim

example : filterUnqWeak (.ensuringAccess .weaklyNoChildren) = .deallocable := rfl
example : filterUnqWeak (.ensuringAccess .strongly) = .ensuringAccess .strongly := rfl

#print axioms sim_make_unique_public
#print axioms sim_make_local_public
#print axioms sim_protected_unprotect
#print axioms sim_protected_unprotect_public
#print axioms sim_protected_unprotect_unique_reserved
#print axioms sim_protected_unprotect_unique_active
#print axioms targetRed_call
#print axioms sourceRed_call
#print axioms publishReserved

end Simuliris.TreeBorrows.Test
