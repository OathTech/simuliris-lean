/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/examples/heap_test.v at 669e5f6.
-/
module

public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.Proofmode
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.SimpleInv.Inv

/-! Heap tactic examples with a trivial invariant and the simple bijection. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv.Examples.HeapTest
open SimpLang Iris Iris.BI
local notation "simV" => sim (Λ := simpLang)

namespace FixBI
variable {GF : BundledGFunctors} [SHeapGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.sheapInv_instance_0]
scoped instance trivialInv : SHeapInv GF where
  sheapInv _ _ _ := iprop(⌜True⌝)
  sheapExtRel _ _ _ := iprop(⌜True⌝)
  sheapInv_pure_prim_step _ _ _ _ _ _ _ _ := .rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.sheapInvStateIndependent_instance_0]
scoped instance trivialInv_independent : SHeapInvStateIndependent (GF := GF) where
  sheapInv_state_independent _ _ _ _ _ _ := .rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.val_rel]
def valRel (v w : Val) : IProp GF := iprop(⌜v = w⌝)

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.test_load]
theorem test_load (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#4) -∗ l₂ ↦s sv(#4) -∗ simV valRel π sl(!#l) sl(!#l₂) := by
  iintro Ht Hs
  target_load
  source_load
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.test_store]
theorem test_store (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#4) -∗ l₂ ↦s sv(#4) -∗
      simV valRel π sl(#l <- #42) sl(#l₂ <- #1337) := by
  iintro Ht Hs
  target_store
  source_store
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.test_alloc]
theorem test_alloc (π : ThreadId) :
    ⊢ simV valRel π sl(ref #2 ;; #()) sl(ref #4 ;; #()) := by
  istart
  target_alloc l₁ as Ht Hft
  source_alloc l₂ as Hs Hfs
  sim_pures
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.test_free]
theorem test_free (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#42) -∗ l₂ ↦s sv(#1337) -∗ † l …t 1 -∗ † l₂ …s 1 -∗
      simV valRel π (Free(sl(#l))) (Free(sl(#l₂))) := by
  iintro Ht Hs Hft Hfs
  target_free
  source_free
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.fix_bi.test_freeN]
theorem test_freeN (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t∗ [sv(#42), sv(#99)] -∗ l₂ ↦s∗ [sv(#1337), sv(#420), sv(#666)] -∗
      † l …t 2 -∗ † l₂ …s 3 -∗ simV valRel π (.freeN sl(#2) sl(#l)) (.freeN sl(#3) sl(#l₂)) := by
  iintro Ht Hs Hft Hfs
  target_free
  · rfl
  source_free
  · rfl
  sim_val
  imodintro
  apply pure_intro
  rfl

end FixBI

namespace BijTest
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_load]
theorem test_load (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#4) -∗ l₂ ↦s sv(#4) -∗ simV val_rel π sl(!#l) sl(!#l₂) := by
  iintro Ht Hs
  target_load
  source_load
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_store]
theorem test_store (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#4) -∗ l₂ ↦s sv(#4) -∗
      simV val_rel π sl(#l <- #42) sl(#l₂ <- #1337) := by
  iintro Ht Hs
  target_store
  source_store
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_insert]
theorem test_insert (π : ThreadId) (l l₂ : Loc) :
    ⊢ l ↦t sv(#4) -∗ l₂ ↦s sv(#4) -∗ † l …t 1 -∗ † l₂ …s 1 -∗
      simV val_rel π sl(#l <- #42) sl(#l₂ <- #42) := by
  iintro Ht Hs Hft Hfs
  to_sim
  iapply sim_bij_insert π l l₂ sv(#4) sv(#4) _ _ _ $$ Hft Hfs Ht Hs []
  · apply pure_intro
    rfl
  iintro Hb
  iapply sim_bij_store π l l₂ sv(#42) sv(#42) .na1 _ $$ Hb []
  · apply pure_intro
    rfl
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_bij_store]
theorem test_bij_store (π : ThreadId) (lₜ lₛ : Loc) :
    ⊢ lₜ ↔h lₛ -∗ simV val_rel π sl(#lₜ <- #42) sl(#lₛ <- #42) := by
  iintro H
  sim_store
  · apply pure_intro
    rfl
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_bij_load]
theorem test_bij_load (π : ThreadId) (lₜ lₛ : Loc) :
    ⊢ lₜ ↔h lₛ -∗ simV val_rel π sl(!#lₜ) sl(!#lₛ) := by
  iintro H
  sim_load vt vs as Ha
  sim_val
  imodintro
  iexact Ha

@[rocq_alias simuliris.simulang.simple_inv.examples.heap_test.bij_test.test_bij_free]
theorem test_bij_free (π : ThreadId) (lₜ lₛ : Loc) :
    ⊢ lₜ ↔h lₛ -∗ simV val_rel π (Free(sl(#lₜ))) (Free(sl(#lₛ))) := by
  iintro #H
  sim_free
  sim_val
  imodintro
  apply pure_intro
  rfl

end BijTest
end Simuliris.SimuLang.SimpleInv.Examples.HeapTest
