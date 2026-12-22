module

import Simuliris.SimuLang.LogRelStructural

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI GMap
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)

variable (R : Loc → Loc → IProp GF) (T : ThreadId → IProp GF)
variable (H : ExprHead → Prop) (hs : LogRelStructural R T H)

local notation "logR" => genLogRel (Λ := simpLang) (genValRel R) T

include hs

-- The second occurrence changes under a fork, as in the context test in Wf.
private theorem liftSecond (eₜ eₛ : Expr) (h : GenExprWf H (.fork (.pair eₛ eₛ))) :
    ⊢ logR eₜ eₛ -∗ logR (.fork (.pair eₛ eₜ)) (.fork (.pair eₛ eₛ)) :=
  genLogRel_ctx R T H [.pairR eₛ, .fork] eₜ eₛ hs
    (((expr_genCtxWf_fill H eₛ [.pairR eₛ, .fork]).mp h).2)

-- na_inv/examples/paper.v uses the primed form with ownership at the
-- free variables alone, projected from a single map of pairs.
private theorem projectedMaps [∀ t s, Persistent (R t s)]
    (π : ThreadId) (m : GMap Ident (Val × Val)) (e : Expr)
    (Φ : Expr → Expr → IProp GF) (hw : GenExprWf H e) :
    ⊢ substMapRel (Λ := simpLang) (genValRel R) (freeVars e) m -∗ T π -∗
      (∀ vₜ vₛ, T π -∗ genValRel R vₜ vₛ -∗ Φ (.val vₜ) (.val vₛ)) -∗
      simExpr (Λ := simpLang) Φ π (substMap (fmap Prod.fst m) e) (substMap (fmap Prod.snd m) e) := by
  iintro Hm HT HΦ
  ihave %h := substMapRel_dom (Λ := simpLang) _ _ _ $$ Hm
  iapply sim_refl' R T H π _ _ e Φ (by simp) (by simpa only [dom_fmap] using h) hs hw $$ [Hm] HT HΦ
  rw [mapZip_fst_snd]
  iexact Hm

#print axioms genLogRel_refl
#print axioms genLogRel_ectx
#print axioms genLogRel_ctx
#print axioms sim_refl'
#print axioms sim_refl
#print axioms liftSecond
#print axioms projectedMaps

end Simuliris.SimuLang.Test
