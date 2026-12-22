module

import Simuliris.Logic.Satisfiable

open Iris Iris.BI Simuliris

variable {PROP : Type u} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
  {sat : PROP → Prop} [Satisfiable sat]
local bi PROP

-- The satisfiability eliminations at simulation/adequacy.v:331–337.
-- The witness type may be larger than PROP.
example {S : Type v} {G : Type (u+1)} (I : S → S → PROP) (F P : G → PROP)
    (s t : S) (hi : ⊢ I s t)
    (h : sat iprop(∀ x y, I x y -∗ |==> ∃ g, F g ∗ P g)) :
    ∃ g, satFrame (sat := sat) (F g) (P g) := by
  have hs := sat_forall _ s h
  have ht := sat_forall _ t hs
  have hu := sat_wand _ _ hi ht
  obtain ⟨g, hg⟩ := sat_exists (fun g => iprop(F g ∗ P g)) (sat_bupd _ hu)
  exact ⟨g, sat_frame_intro _ _ _ .rfl hg⟩

-- The framed instance also has to work for the eliminations inside msim.
example {X : Type v} (F : PROP) (P : X → PROP) (D : X → Prop)
    (h : satFrame (sat := sat) F iprop(|==> ∃ x, ⌜D x⌝ ∗ P x)) :
    ∃ x, D x ∧ satFrame (sat := sat) F (P x) := by
  obtain ⟨x, hx⟩ := sat_exists (fun x => iprop(⌜D x⌝ ∗ P x)) (sat_bupd _ h)
  obtain ⟨hd, hp⟩ := sat_sep _ _ hx
  exact ⟨x, sat_elim _ hd, hp⟩

#print axioms sat_exists
#print axioms sat_or
#print axioms sat_impl
#print axioms sat_wand
#print axioms satFrame_satisfiable
#print axioms isat_iff
#print axioms isat_satisfiable
#print axioms isat_intro
#print axioms isat_later_false
