module

import Simuliris.SimuLang.SimpleInv.Inv

namespace Simuliris.SimuLang.SimpleInv.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)
local notation "simV" => sim (Λ := simpLang)

private theorem loadUnderContext (π : ThreadId) (t s : Loc) :
    ⊢ t ↔h s -∗ simV val_rel π sl(let: x := !#t in x) sl(let: y := !#s in y) := by
  iintro #Hbij
  fail_if_success sim_load s u
  fail_if_success sim_load w w
  fail_if_success sim_load w u as Hbij
  sim_load vt vs as Hv
  sim_pures
  sim_val
  imodintro
  iexact Hv

-- The continuation of sim_store must be selected among the goals it produced.
-- Leave an unrelated goal pending throughout the proof.
private theorem writeAndFree (π : ThreadId) (t s : Loc) (v w : Val)
    (Φ : Val → Val → IProp GF) :
    (⊢ t ↔h s -∗ val_rel v w -∗ Φ sv(#()) sv(#()) -∗
      simV Φ π (.let_ .anon (.store .sc sl(#t) (.val v)) (Free(sl(#t))))
        (.let_ .anon (.store .sc sl(#s) (.val w)) (Free(sl(#s))))) ∧ True := by
  constructor
  iintro Hbij Hv HΦ
  sim_store
  · iexact Hv
  sim_free
  fail_if_success iclear Hbij
  sim_val
  imodintro
  iexact HΦ
  trivial

-- A store through a persistent bijection leaves the entry available to the next load.
private theorem storeThenLoad (π : ThreadId) (t s : Loc) (v w : Val) :
    ⊢ t ↔h s -∗ val_rel v w -∗
      simV (fun x y => iprop(t ↔h s ∗ val_rel x y)) π
        (.let_ .anon (.store .na1 sl(#t) (.val v)) sl(!ˢᶜ#t))
        (.let_ .anon (.store .na1 sl(#s) (.val w)) sl(!ˢᶜ#s)) := by
  iintro #Hbij Hv
  sim_store
  · iexact Hv
  sim_load vt vs as Hread
  sim_val
  imodintro
  iframe Hbij Hread

private theorem pairedRead (π : ThreadId) (t s : Loc) :
    ⊢ t ↔h s -∗ simV val_rel π sl(!ˢᶜ#t) sl(!ˢᶜ#s) := by
  iintro Hbij
  sim_load vt vs
  sim_val
  imodintro
  iassumption

example (π : ThreadId) (t s : Loc) :
    ⊢ t ↔h s -∗ simV val_rel π sl(!#t) sl(!ˢᶜ#s) -∗ simV val_rel π sl(!#t) sl(!ˢᶜ#s) := by
  iintro #Hbij H
  fail_if_success sim_load vt vs
  iexact H

-- Related full cells can escape into the invariant. After the read we
-- retain both the location pair and the newly obtained value pair.
private theorem escapeAndRead (π : ThreadId) (t s : Loc) (v w : Val) :
    ⊢ † t …t 1 -∗ † s …s 1 -∗ t ↦t v -∗ s ↦s w -∗ val_rel v w -∗
      simV (fun x y => iprop(t ↔h s ∗ val_rel x y)) π sl(!#t) sl(!#s) := by
  iintro Hft Hfs Ht Hs Hv
  to_sim
  iapply sim_bij_insert $$ Hft Hfs Ht Hs Hv
  iintro #Hbij
  sim_load x y as Hxy
  sim_val
  imodintro
  iframe Hbij Hxy

#print axioms escapeAndRead
#print axioms sim_bij_contains_globalbij
#print axioms sim_bij_load
#print axioms sim_bij_store
#print axioms sim_bij_free
#print axioms sim_bij_insertN
#print axioms sim_bij_insert
#print axioms loadUnderContext
#print axioms writeAndFree
#print axioms storeThenLoad
#print axioms pairedRead

end Simuliris.SimuLang.SimpleInv.Test
