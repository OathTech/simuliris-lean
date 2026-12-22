/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/base.v:760–772,797–808 at 4bfcd9aa.
-/
module

public import Iris.Algebra.OFE

/-! stdpp associates triples and quadruples to the left. Keep that shape at fixpoint boundaries. -/

@[expose] public section

namespace Simuliris.Stdpp

variable {A B C D E : Type _}

abbrev uncurry3 (f : A → B → C → D) (p : (A × B) × C) := f p.1.1 p.1.2 p.2

abbrev curry3 (f : (A × B) × C → D) (a : A) (b : B) (c : C) := f ((a, b), c)

abbrev uncurry4 (f : A → B → C → D → E) (p : ((A × B) × C) × D) :=
  f p.1.1.1 p.1.1.2 p.1.2 p.2

abbrev curry4 (f : ((A × B) × C) × D → E) (a : A) (b : B) (c : C) (d : D) := f (((a, b), c), d)

theorem curry3_uncurry3 (f : A → B → C → D) : curry3 (uncurry3 f) = f := rfl
theorem uncurry3_curry3 (f : (A × B) × C → D) (p) : uncurry3 (curry3 f) p = f p := rfl

theorem curry4_uncurry4 (f : A → B → C → D → E) : curry4 (uncurry4 f) = f := rfl
theorem uncurry4_curry4 (f : ((A × B) × C) × D → E) (p) : uncurry4 (curry4 f) p = f p := rfl

open Iris Iris.OFE
variable {SI : Type _} [SIdx SI]
local stepindex SI
variable [OFE A] [OFE B] [OFE C] [OFE D] [OFE E]

theorem curry4_ne {f : ((A × B) × C) × D → E} (hf : NonExpansive f) :
    NonExpansive₄ (curry4 f) where
  ne _ _ _ ha _ _ hb _ _ hc _ _ hd := hf.ne ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩

theorem uncurry4_ne {f : A → B → C → D → E} (hf : NonExpansive₄ f) :
    NonExpansive (uncurry4 f) where
  ne {_ _ _} (h : ((_ ∧ _) ∧ _) ∧ _) := hf.ne h.1.1.1 h.1.1.2 h.1.2 h.2

end Simuliris.Stdpp
