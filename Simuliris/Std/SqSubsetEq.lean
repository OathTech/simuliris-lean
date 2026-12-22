/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/base.v at 4bfcd9aa.
-/
module

@[expose] public section

namespace Simuliris.Stdpp

/-- A separate order relation, independent of a type's ordinary comparison. -/
class SqSubsetEq (A : Type _) where
  sqsubseteq : A → A → Prop

export SqSubsetEq (sqsubseteq)
scoped infix:50 " ⊑ " => sqsubseteq

@[instance_reducible] def sqLE (A : Type _) [SqSubsetEq A] : LE A := ⟨sqsubseteq⟩

end Simuliris.Stdpp
