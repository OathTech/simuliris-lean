/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/examples/reorder_malloc.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.SimpleInv.Inv
public import Simuliris.SimuLang.SimpleInv.Adequacy

/-! Reorder two allocations before passing them to a continuation. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv.Examples.ReorderMalloc
open SimpLang Iris Iris.BI

section Reorder
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.examples.reorder_malloc.alloc2_and_cont]
def alloc2_and_cont : Expr :=
  sl(let: l1 := ref v1 in
     let: l2 := ref v2 in
     &(.call sl(cont) sl((l1, l2))))

@[rocq_alias simuliris.simulang.simple_inv.examples.reorder_malloc.alloc2_and_cont']
def alloc2_and_cont' : Expr :=
  sl(let: l2 := ref v2 in
     let: l1 := ref v1 in
     &(.call sl(cont) sl((l1, l2))))

@[rocq_alias simuliris.simulang.simple_inv.examples.reorder_malloc.alloc2_reorder]
theorem alloc2_reorder : ⊢ log_rel alloc2_and_cont alloc2_and_cont' := by
  log_rel
  iintro %ct %cs #Hc %t₁ %s₁ #Hv₁ %t₂ %s₂ #Hv₂ !> %π -
  source_alloc l₁s as H₁s Ha₁s
  source_alloc l₂s as H₂s Ha₂s
  sim_pures
  discr_source
  val_discr_source Hc
  sim_pures
  target_alloc l₁t as H₁t Ha₁t
  target_alloc l₂t as H₂t Ha₂t
  sim_pures
  to_sim
  iapply sim_bij_insert π l₁t l₂s t₁ s₁ _ _ _ $$ Ha₁t Ha₂s H₁t H₂s Hv₁
  iintro #Hb₁
  iapply sim_bij_insert π l₂t l₁s t₂ s₂ _ _ _ $$ Ha₂t Ha₁s H₂t H₁s Hv₂
  iintro #Hb₂
  iapply sim_call π _ _ _ _ _ _ rfl rfl
  · dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
    rw [show val_rel sv((#l₁t, #l₂t)) sv((#l₂s, #l₁s)) =
      (iprop(l₁t ↔h l₂s ∗ l₂t ↔h l₁s) : IProp GF) from rfl]
    iframe Hb₁ Hb₂
  iintro %u %v Ha
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
  iframe Ha

end Reorder

section Closed
@[rocq_alias simuliris.simulang.simple_inv.examples.reorder_malloc.alloc2_reorder_ctx]
theorem alloc2_reorder_ctx : CtxRef alloc2_and_cont alloc2_and_cont' := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact alloc2_reorder

end Closed
end Simuliris.SimuLang.SimpleInv.Examples.ReorderMalloc
