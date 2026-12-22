module

import Simuliris.SimuLang.NaInv.Inv

namespace Simuliris.SimuLang.NaInv.Test
open Iris Iris.BI SimpLang
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [NaGS GF]

-- A load leaves another pending read in place, including its target and share.
private theorem loadWithReader (π : ThreadId) (t s t' s' : Loc) (q : Qp) (hne : s ≠ s') :
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert s' (t', .naRead q);
    ⊢ t ↔h s -∗ naLocs π c -∗
      simExpr (Λ := simpLang) (fun u v =>
        iprop(∃ x y : Val, ⌜u = .val x ∧ v = .val y⌝ ∗ val_rel x y ∗ naLocs π c)) π
        (.load .na1 sl(#t)) (.load .na1 sl(#s)) := by
  intro c
  iintro Hrel Hc
  iapply sim_bij_load_na π t s _ c (by unfold c; rw [GMap.lookup_insert_ne hne]; simp) $$ Hrel Hc
  iintro %x %y Hv Hc
  iapply simExpr_base (Λ := simpLang)
  iexists x, y
  iframe Hv Hc
  ipureintro
  exact ⟨rfl, rfl⟩

-- Only the first phase of a non-atomic store has unconditional support.
private theorem storeSupport : SHeapInvSupportsStore (GF := GF) .na1 := by
  fail_if_success have : SHeapInvSupportsStore (GF := GF) .sc := by infer_instance
  fail_if_success have : SHeapInvSupportsStore (GF := GF) .na2 := by infer_instance
  infer_instance

#print axioms naBij_access
#print axioms sim_bij_exploit_store
#print axioms sim_bij_exploit_load
#print axioms sim_bij_release
#print axioms sim_bij_store_na
#print axioms sim_bij_store_sc
#print axioms sim_bij_store_sc_source
#print axioms sim_bij_load_na
#print axioms sim_bij_load_sc
#print axioms sim_bij_free
#print axioms sim_bij_fork
#print axioms sim_bij_insertN
#print axioms sim_bij_freeable_ne
#print axioms loadWithReader
#print axioms storeSupport

end Simuliris.SimuLang.NaInv.Test
