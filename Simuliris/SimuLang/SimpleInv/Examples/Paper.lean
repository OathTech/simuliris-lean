/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/examples/paper.v at 669e5f6.
-/
module

public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.ClassInstances
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Hoare
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.SimpleInv.Inv
public import Simuliris.SimuLang.SimpleInv.Adequacy

/-! Section 2 of the Simuliris paper. Each example has a quadruple,
a logical relation proof and a contextual refinement theorem. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv.Examples.Paper
open SimpLang Iris Iris.BI

section FixBI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_1_unopt]
def ex_2_1_unopt : Expr := sl(let: y := ref #42 in !y)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_1_opt]
def ex_2_1_opt : Expr := sl(let: y := ref #42 in #42)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_1]
theorem ex_2_1 (π : ThreadId) :
    ⊢ {{{ True }}} ex_2_1_opt ⪯[π] ex_2_1_unopt
      {{{ liftPost (Λ := simpLang) (fun v w => iprop(⌜v = w⌝)) }}} := by
  unfold hoareSim ex_2_1_opt ex_2_1_unopt
  iintro !> _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  sim_pures
  source_load
  sim_val
  imodintro
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_1_log]
theorem ex_2_1_log : ⊢ log_rel ex_2_1_opt ex_2_1_unopt := by
  log_rel
  iintro !> %π _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  sim_pures
  source_load
  sim_val
  imodintro
  isplit
  · itrivial
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_1_unopt]
def ex_2_2_1_unopt : Expr :=
  sl(let: y := ref #42 in
    &(Expr.call sl(f#"f") sl(#23)) ;;
    !y)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_1_opt]
def ex_2_2_1_opt : Expr :=
  sl(let: y := ref #42 in
    &(Expr.call sl(f#"f") sl(#23)) ;;
    #42)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_1]
theorem ex_2_2_1 (π : ThreadId) :
    ⊢ {{{ True }}} ex_2_2_1_opt ⪯[π] ex_2_2_1_unopt
      {{{ liftPost (Λ := simpLang) (fun v w => iprop(⌜v = w⌝)) }}} := by
  unfold hoareSim ex_2_2_1_opt ex_2_2_1_unopt
  iintro !> _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  sim_pures
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v _
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  source_load
  sim_pures
  sim_val
  imodintro
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_1_log]
theorem ex_2_2_1_log : ⊢ log_rel ex_2_2_1_opt ex_2_2_1_unopt := by
  log_rel
  iintro !> %π _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  sim_pures
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v _
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  source_load
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_2_unopt]
def ex_2_2_2_unopt : Expr :=
  sl(let: y := ref #42 in
    let: z := !y in
    &(Expr.call sl(f#"f") sl(y)) ;;
    !y + z)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_2_opt]
def ex_2_2_2_opt : Expr :=
  sl(let: y := ref #42 in
    let: z := #42 in
    &(Expr.call sl(f#"f") sl(y)) ;;
    !y + z)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_2]
theorem ex_2_2_2 (π : ThreadId) :
    ⊢ {{{ True }}} ex_2_2_2_opt ⪯[π] ex_2_2_2_unopt
      {{{ liftPost (Λ := simpLang) (fun v w => iprop(⌜v = w⌝)) }}} := by
  unfold hoareSim ex_2_2_2_opt ex_2_2_2_unopt
  iintro !> _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  source_load
  sim_pures
  -- Give the escaping locations to the bijection before calling f.
  to_sim
  iapply sim_bij_insert $$ Hft Hfs Ht Hs []
  · apply pure_intro
    rfl
  iintro #Hb
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel, genValRel]
    iexact Hb
  iintro %u %v _
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  sim_pures
  sim_load vt vs as Hv
  -- Source safety of addition forces the loaded source value to be an integer.
  discr_source
  val_discr_source Hv
  sim_pures
  sim_val
  imodintro
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_2_log]
theorem ex_2_2_2_log : ⊢ log_rel ex_2_2_2_opt ex_2_2_2_unopt := by
  log_rel
  iintro !> %π _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  source_load
  sim_pures
  -- Give the escaping locations to the bijection before calling f.
  to_sim
  iapply sim_bij_insert $$ Hft Hfs Ht Hs []
  · apply pure_intro
    rfl
  iintro #Hb
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel, genValRel]
    iexact Hb
  iintro %u %v _
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  sim_pures
  sim_load vt vs as Hv
  -- Source safety of addition forces the loaded source value to be an integer.
  discr_source
  val_discr_source Hv
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_3_unopt]
def ex_2_3_unopt : Expr :=
  sl(let: p := &(Expr.call sl(f#"f") sl(#())) in
    let: x := &(Expr.fst sl(p)) in
    let: y := &(Expr.snd sl(p)) in
    let: z := x quot y in
    if: y ≠ #0 then
      &(Expr.call sl(f#"g") sl(z))
    else &(Expr.call sl(f#"h") sl(z)))

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_3_opt]
def ex_2_3_opt : Expr :=
  sl(let: p := &(Expr.call sl(f#"f") sl(#())) in
    let: x := &(Expr.fst sl(p)) in
    let: y := &(Expr.snd sl(p)) in
    let: z := x quot y in
    &(Expr.call sl(f#"g") sl(z)))

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_3]
theorem ex_2_3 (π : ThreadId) :
    ⊢ {{{ True }}} ex_2_3_opt ⪯[π] ex_2_3_unopt
      {{{ liftPost (Λ := simpLang) (fun _ _ => iprop(True)) }}} := by
  unfold hoareSim ex_2_3_opt ex_2_3_unopt
  iintro !> _
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v Hv
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  sim_pures
  source_bind (.fst _)
  -- The source projection must be safe, so the return value is a pair.
  discr_source
  dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel]
  icases genValRel_pair_source $$ Hv with ⟨%xt, %yt, %rfl, Hx, Hy⟩
  source_pures
  sim_pures
  source_bind (.binOp .quot _ _)
  -- The subsequent source division forces two integers and a nonzero divisor.
  discr_source
  rename_i x y hne
  source_pure _
  · simp [binOpEval, binOpEvalInt, hne]
    rfl
  val_discr_source Hx
  val_discr_source Hy
  target_pure _
  · simp [binOpEval, binOpEvalInt, hne]
    rfl
  generalize x.tdiv y = z
  sim_pures
  rw [decide_eq_false (show sv(#y) ≠ sv(#0) by simp [hne])]
  sim_pures
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %v %w H
  rw [show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl,
    show Expr.val w = Simuliris.ofVal (Λ := simpLang) w from rfl]
  iapply liftPost_val (Λ := simpLang) _ v w
  itrivial

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_3_log]
theorem ex_2_3_log : ⊢ log_rel ex_2_3_opt ex_2_3_unopt := by
  log_rel
  iintro !> %π _
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v Hv
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  sim_pures
  source_bind (.fst _)
  -- The source projection must be safe, so the return value is a pair.
  discr_source
  dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel]
  icases genValRel_pair_source $$ Hv with ⟨%xt, %yt, %rfl, Hx, Hy⟩
  source_pures
  sim_pures
  source_bind (.binOp .quot _ _)
  -- The subsequent source division forces two integers and a nonzero divisor.
  discr_source
  rename_i x y hne
  source_pure _
  · simp [binOpEval, binOpEvalInt, hne]
    rfl
  val_discr_source Hx
  val_discr_source Hy
  target_pure _
  · simp [binOpEval, binOpEvalInt, hne]
    rfl
  generalize x.tdiv y = z
  sim_pures
  rw [decide_eq_false (show sv(#y) ≠ sv(#0) by simp [hne])]
  sim_pures
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %v %w H
  rw [show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl,
    show Expr.val w = Simuliris.ofVal (Λ := simpLang) w from rfl]
  iapply liftPost_val (Λ := simpLang) _ v w
  isplit
  · itrivial
  iexact H

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_4_unopt]
def ex_2_4_unopt : Expr :=
  sl(let: x := ref #0 in
    while: &(Expr.call sl(f#"f") sl(!x)) do
      &(Expr.call sl(f#"g") sl(!x))
    od)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_4_opt]
def ex_2_4_opt : Expr :=
  sl(let: x := ref #0 in
    let: r := !x in
    while: &(Expr.call sl(f#"f") sl(r)) do
      &(Expr.call sl(f#"g") sl(r))
    od)

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_4]
theorem ex_2_4 (π : ThreadId) :
    ⊢ {{{ True }}} ex_2_4_opt ⪯[π] ex_2_4_unopt
      {{{ liftPost (Λ := simpLang) (fun _ _ => iprop(True)) }}} := by
  unfold hoareSim ex_2_4_opt ex_2_4_unopt
  iintro !> _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  target_load
  sim_pures
  -- Carry both size tokens as well as the unchanged values around the loop.
  let inv : IProp GF := iprop(† s …s 1 ∗ † t …t 1 ∗ s ↦s sv(#0) ∗ t ↦t sv(#0))
  to_sim
  iapply sim_while_while inv $$ [Hfs Hft Hs Ht]
  · unfold inv
    iframe Hfs Hft Hs Ht
  unfold inv
  iintro !> ⟨Hfs, Hft, Hs, Ht⟩
  source_load
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v Hv
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  discr_source
  dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel]
  val_discr_source Hv
  rename_i b _
  cases b
  · sim_pures
    iapply simExpr_base
    ileft
    rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
    iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
    itrivial
  · sim_pures
    source_load
    sim_bind (.call _ _) (.call _ _)
    to_sim
    iapply sim_call _ _ _ _ _ _ _ rfl rfl
    · apply pure_intro
      rfl
    iintro %u' %v' _
    rw [show Expr.val u' = Simuliris.ofVal (Λ := simpLang) u' from rfl,
      show Expr.val v' = Simuliris.ofVal (Λ := simpLang) v' from rfl]
    iapply liftPost_val (Λ := simpLang) _ u' v'
    sim_pures
    iapply simExpr_base
    iright
    iframe Hfs Hft Hs Ht
    isplitr <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_4_log]
theorem ex_2_4_log : ⊢ log_rel ex_2_4_opt ex_2_4_unopt := by
  log_rel
  iintro !> %π _
  source_alloc s as Hs Hfs
  target_alloc t as Ht Hft
  target_load
  sim_pures
  -- Carry both size tokens as well as the unchanged values around the loop.
  let inv : IProp GF := iprop(† s …s 1 ∗ † t …t 1 ∗ s ↦s sv(#0) ∗ t ↦t sv(#0))
  to_sim
  iapply sim_while_while inv $$ [Hfs Hft Hs Ht]
  · unfold inv
    iframe Hfs Hft Hs Ht
  unfold inv
  iintro !> ⟨Hfs, Hft, Hs, Ht⟩
  source_load
  sim_bind (.call _ _) (.call _ _)
  to_sim
  iapply sim_call _ _ _ _ _ _ _ rfl rfl
  · apply pure_intro
    rfl
  iintro %u %v Hv
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  discr_source
  dsimp only [extRel, sheapGS_simulirisGS, simpleInv, sheapExtRel]
  val_discr_source Hv
  rename_i b _
  cases b
  · sim_pures
    iapply simExpr_base
    ileft
    rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
    iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
    isplit
    · itrivial
    apply pure_intro
    rfl
  · sim_pures
    source_load
    sim_bind (.call _ _) (.call _ _)
    to_sim
    iapply sim_call _ _ _ _ _ _ _ rfl rfl
    · apply pure_intro
      rfl
    iintro %u' %v' _
    rw [show Expr.val u' = Simuliris.ofVal (Λ := simpLang) u' from rfl,
      show Expr.val v' = Simuliris.ofVal (Λ := simpLang) v' from rfl]
    iapply liftPost_val (Λ := simpLang) _ u' v'
    sim_pures
    iapply simExpr_base
    iright
    iframe Hfs Hft Hs Ht
    isplitr <;> ipureintro <;> rfl

end FixBI

section Closed

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_1_ctx]
theorem ex_2_1_ctx : CtxRef ex_2_1_opt ex_2_1_unopt := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact ex_2_1_log

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_1_ctx]
theorem ex_2_2_1_ctx : CtxRef ex_2_2_1_opt ex_2_2_1_unopt := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact ex_2_2_1_log

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_2_2_ctx]
theorem ex_2_2_2_ctx : CtxRef ex_2_2_2_opt ex_2_2_2_unopt := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact ex_2_2_2_log

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_3_ctx]
theorem ex_2_3_ctx : CtxRef ex_2_3_opt ex_2_3_unopt := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact ex_2_3_log

@[rocq_alias simuliris.simulang.simple_inv.examples.paper.ex_2_4_ctx]
theorem ex_2_4_ctx : CtxRef ex_2_4_opt ex_2_4_unopt := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  exact ex_2_4_log

end Closed
end Simuliris.SimuLang.SimpleInv.Examples.Paper
