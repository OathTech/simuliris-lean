module

import Simuliris.SimuLang.Examples.Sum

open Simuliris Simuliris.SimuLang Simuliris.SimuLang.SimpLang
open Simuliris.SimuLang.Examples.Sum Iris Iris.BI

example : ValRelPure sv((#2, (#1, #42))) (.injR (.injL sv(#42))) :=
  .injR (.injL (.lit _))

example : ¬ ValRelPure sv((#2, #0)) (.injL sv(#0)) := by
  intro h
  cases h

example : sourceProg[Ident.ofString "inj1_enc"]? = some inj1_enc := by
  simp [sourceProg]

example : targetProg[Ident.ofString "inj1_enc"]? = none := by
  unfold targetProg
  rw [GMap.lookup_insert_ne (by decide), GMap.lookup_insert_ne (by decide)]
  rfl

variable {GF : BundledGFunctors} [SHeapGS GF]
local stepindex Nat
local bi (IProp GF)

example (π : ThreadId) :
    ⊢ sim (Λ := simpLang) valRel π (applyFunc mul2_target sv((#2, #42)))
      (applyFunc mul2_source (.injR sv(#42))) := by
  istart
  iapply mul2_sim π $$ %sv((#2, #42)) %(.injR sv(#42))
  apply pure_intro
  exact ValRelPure.injR (.lit _)

#print axioms mul2_sim
#print axioms client_sim
