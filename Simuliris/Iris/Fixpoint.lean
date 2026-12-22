/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Iris.BI.Lib.Fixpoint

/-! Distance in both the functional and the argument at a single index.
See iris/bi/lib/fixpoint_mono.v:32–35 at 308f469e. -/

@[expose] public section

namespace Iris
open BI OFE
local stepindex Nat

variable {PROP A : Type _} [BI PROP] [OFE A]

@[rocq_alias iris.bi.lib.fixpoint_mono.least_fixpoint_ne]
theorem least_fixpoint_ne_outer {n : Nat} {F G : (A → PROP) → (A → PROP)} {x y : A}
    (h : ∀ Φ z, F Φ z ≡{n}≡ G Φ z) (hxy : x ≡{n}≡ y) :
    bi_least_fixpoint F x ≡{n}≡ bi_least_fixpoint G y := by
  refine forall_ne fun Φ => ?_
  refine wand_ne.ne ?_ (NonExpansive.ne hxy)
  refine intuitionistically_ne.ne ?_
  refine forall_ne fun z => ?_
  exact wand_ne.ne (h Φ z) (.of_eq rfl)

/-- Iris-Lean proves this instance for every functional. Keep the Rocq
premise at the interface to retain the obligation to check the body. -/
@[rocq_alias iris.bi.lib.fixpoint_mono.least_fixpoint_ne']
theorem least_fixpoint_ne_of_ne (F : (A → PROP) → (A → PROP))
    (_hne : ∀ Φ, NonExpansive Φ → NonExpansive (F Φ)) :
    NonExpansive (bi_least_fixpoint F) := inferInstance

end Iris
