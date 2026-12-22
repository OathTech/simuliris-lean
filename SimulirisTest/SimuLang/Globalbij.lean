module

import Simuliris.SimuLang.Globalbij
import Simuliris.SimuLang.LogRelStructural

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI GMap
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)
variable (R : Loc → Loc → IProp GF) [∀ t s, Persistent (R t s)]
variable (T : ThreadId → IProp GF)

-- Additional target names need no witnesses for the location relation.
example (gt gs : GSet Ident) (h : gs ⊆ gt) :
    ⊢ targetGlobals gt -∗ sourceGlobals gs -∗
      ([∗set] x ∈ gs, R (globalLoc x) (globalLoc x)) -∗ globalbijInterp R := by
  iintro Ht Hs Hr
  unfold globalbijInterp
  iexists gt, gs
  iframe Ht Hs Hr
  ipureintro
  exact h

-- The pure reflexivity case needs no assumptions about a particular
-- thread resource or any of the offset, injection or functionality laws.
private theorem underFork (x : Ident) (H : ExprHead → Prop)
    (h : SHeapInvContainsGlobalbij R) (hs : LogRelStructural R T H)
    (hw : GenCtxWf H [.fork]) :
    ⊢ genLogRel (Λ := simpLang) (genValRel R) T (.fork (.globalVar x)) (.fork (.globalVar x)) :=
  (logRel_global_var R T x h).trans
    (wand_entails (genLogRel_ctx R T H [.fork] (.globalVar x) (.globalVar x) hs hw))

#print axioms globalbijInterp_persistent
#print axioms sourceRed_global'
#print axioms sim_global_var
#print axioms logRel_global_var
#print axioms underFork

end Simuliris.SimuLang.Test
