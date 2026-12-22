module

import Simuliris.SimuLang.NaInv.ReadonlyRefl

namespace Simuliris.SimuLang.NaInv.Test
open SimpLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)

private theorem allocationAllowed (x : Ident) :
    GenExprWf ReadonlyWf (.allocN sl(#1) (.load .na1 (.var x))) := by
  simp [GenExprWf, ReadonlyWf, exprSplitHead, ValWf]

private theorem forbiddenHeads :
    ¬ ReadonlyWf .freeN ∧ ¬ ReadonlyWf .fork ∧ ¬ ReadonlyWf .call ∧
    (∀ o, ¬ ReadonlyWf (.store o)) ∧ ¬ ReadonlyWf (.load .na2) := by
  simp [ReadonlyWf]

-- In the public list API, projecting the second field recovers the fraction.
example {GF : BundledGFunctors} [NaGS GF] (ms : List ((((Loc × Loc) × Val) × Val) × Qp)) :
    IProp GF := pointstoList ms

-- Coverage associates the precise target, source and fraction with a list entry.
private theorem singleReader (t s : Loc) (q : Qp) (v w : Val) :
    NaLocsInPointstoList [((((t, s), v), w), q)]
      ((∅ : GMap Loc (Loc × NaLocsState)).insert s (t, .naRead q)) := by
  intro s' t' ns h
  by_cases he : s' = s
  · subst s'
    simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, v, w, rfl⟩
  · rw [GMap.lookup_insert_ne he] at h
    simp at h

#print axioms sim_bij_load_pointstolist
#print axioms readonly_logRel_structural
#print axioms allocationAllowed
#print axioms forbiddenHeads
#print axioms singleReader

end Simuliris.SimuLang.NaInv.Test
