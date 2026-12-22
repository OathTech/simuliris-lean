module

import Simuliris.StackedBorrows.Examples.Lib

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem noPlaceInitializer (p : Prog) (σ : State) (T U : Ty) (l : Loc) (t : Tag) :
    ¬ Safe (Λ := borLang) p (newPlace T (.place l t U)) σ := by
  intro h
  obtain ⟨_, _, _, _, he, _⟩ := newPlace_safe_reach p σ T (.place l t U) h
  contradiction

theorem initializerLength (p : Prog) (σ : State) (T : Ty) (v : Value)
    (h : Safe (Λ := borLang) p (newPlace T (.val v)) σ) : v.length = tsize T := by
  obtain ⟨_, _, _, _, he, hv⟩ := newPlace_safe_reach p σ T (.val v) h
  cases he
  exact hv

#print axioms sim_new_place_local
#print axioms newPlace_safe_reach
#print axioms noPlaceInitializer
#print axioms initializerLength

end Simuliris.StackedBorrows.Examples.Test
