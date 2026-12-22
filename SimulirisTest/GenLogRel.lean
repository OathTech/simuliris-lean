module

import Simuliris.Simulation.GenLogRel
import Simuliris.SimuLang.GenValRel

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimulirisGS (IProp GF) simpLang]
local bi (IProp GF)

-- The singleton closing substitution consumed in gen_refl.v:20–31.
example (R : Loc → Loc → IProp GF) (own : ThreadId → IProp GF) (x : Ident) (t s : Expr)
    (hext : ∀ (v w : Val) π, extRel (Λ := simpLang) π v w ⊣⊢ own π ∗ genValRel R v w)
    (hvars : freeVars t ∪ freeVars s ⊆ {x}) :
    ⊢ genLogRel (Λ := simpLang) (genValRel R) own t s -∗ funcRel (Λ := simpLang) (x, t) (x, s) := by
  iintro Hlog
  unfold funcRel
  iintro %v %w %π Hvw
  icases (hext v w π).mp $$ Hvw with ⟨Hthread, Hval⟩
  iapply sim_wand (Λ := simpLang) _ _ (fun a b => iprop(own π ∗ genValRel R a b)) _ _
    $$ [Hlog Hval Hthread] []
  · rw [show simpLang.applyFunc = SimpLang.applyFunc from rfl]
    simp only [applyFunc, ← substMap_singleton]
    iapply genLogRel_singleton (Λ := simpLang) (genValRel R) own t s v w x π hvars
      $$ Hlog Hval Hthread
  · iintro %a %b H
    iapply (hext a b π).mpr $$ H

#print axioms progRel_union
#print axioms progRel_refl_insert
#print axioms substMapRel_dom
#print axioms substMapRel_insert
#print axioms genLogRel_closed
#print axioms genLogRel_singleton
#print axioms genLogRel_subst

end Simuliris.SimuLang.Test
