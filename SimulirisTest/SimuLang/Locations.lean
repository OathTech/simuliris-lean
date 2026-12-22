module

import Simuliris.SimuLang.Locations

open Simuliris Simuliris.SimuLang Iris Iris.BI

section
variable {PROP : Type _} [BI PROP] [BIAffine PROP] {A B C : Type _}
local bi PROP

-- SimuLang heapbij.v:215–216 extracts a whole list of witnesses then
-- projects a two-list assertion using the length equality.
example (l₁ : List A) (l₂ : List B) (Φ : Nat → A → B → C → PROP) (h : l₁.length = l₂.length) :
    ⊢ ([∗list] i ↦ a;b ∈ l₁;l₂, ∃ c, Φ i a b c) -∗
      ∃ xs : List C, ⌜xs.length = l₂.length⌝ ∗
        [∗list] i ↦ b ∈ l₂, ∃ a, ⌜l₁[i]? = some a⌝ ∗ ∃ c, ⌜xs[i]? = some c⌝ ∗ Φ i a b c := by
  iintro Hl
  icases bigSepL2_exist l₁ l₂ Φ $$ Hl with ⟨%xs, %hlen, Hxs⟩
  iexists xs
  isplitr
  · ipureintro
    exact hlen.trans h
  iapply (bigSepL2_to_sepL_right l₁ l₂
    (fun i a b => iprop(∃ c, ⌜xs[i]? = some c⌝ ∗ Φ i a b c)) h).mp
  iexact Hxs

end

-- Unbounded offsets remember the block. A fresh dynamic block cannot
-- reach a previously allocated location, including negative offsets.
example (used : GSet DynBlock) (l : Loc) (b : DynBlock) (i : Int)
    (h : l.block = .dyn b) (hb : b ∈ used) : dynLoc (Stdpp.fresh used) +ₗ i ≠ l := by
  intro he
  have he' := Block.dyn.inj ((congrArg Loc.block he).trans h)
  exact Stdpp.is_fresh used (he'.symm ▸ hb)

-- The product instance at the pin chooses a fresh offset in the default block.
example : Stdpp.Infinite.fresh [⟨.dyn .xH, 0⟩] = (⟨.dyn .xH, 1⟩ : Loc) := rfl
example : Stdpp.Infinite.fresh [⟨.dyn (.xO .xH), 7⟩, ⟨.dyn .xH, -1⟩] =
    (⟨.dyn .xH, 8⟩ : Loc) := rfl

example (xs ys : List Loc) (h : xs.Perm ys) :
    Stdpp.Infinite.fresh xs = Stdpp.Infinite.fresh ys := Stdpp.Infinite.fresh_perm h

example (l : Loc) : Pos.Countable.decode (Pos.Countable.encode l) = some l :=
  Pos.Countable.decode_encode l

#print axioms bigSepL2_exist
#print axioms bigSepL2_to_sepL_right
#print axioms blockCountable
#print axioms locCountable
#print axioms blockInfinite
#print axioms locInfinite
#print axioms locAdd_assoc
#print axioms locAdd_inj
