/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/examples/sum.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.Proofmode

/-! Sum encoding by tagged pairs. The example provides a simulation for two
functions. Its value relation has no heap support or adequacy theorem. -/

@[expose] public section

namespace Simuliris.SimuLang.Examples.Sum
open SimpLang Iris Iris.BI

variable {GF : BundledGFunctors} [SHeapGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.examples.sum.val_rel_pure]
inductive ValRelPure : Val → Val → Prop where
  | lit (l : BaseLit) : ValRelPure (.lit l) (.lit l)
  | injL {v₁ v₂} : ValRelPure v₁ v₂ → ValRelPure sv((#1, &v₁)) (.injL v₂)
  | injR {v₁ v₂} : ValRelPure v₁ v₂ → ValRelPure sv((#2, &v₁)) (.injR v₂)
  | pair {v₁ v₂ v₁' v₂'} : ValRelPure v₁ v₁' → ValRelPure v₂ v₂' →
      ValRelPure (.pair v₁ v₂) (.pair v₁' v₂')

attribute [rocq_alias simuliris.simulang.examples.sum.val_rel_lit] ValRelPure.lit
attribute [rocq_alias simuliris.simulang.examples.sum.val_rel_injL] ValRelPure.injL
attribute [rocq_alias simuliris.simulang.examples.sum.val_rel_injR] ValRelPure.injR
attribute [rocq_alias simuliris.simulang.examples.sum.val_rel_pair] ValRelPure.pair

@[rocq_alias simuliris.simulang.examples.sum.val_rel]
def valRel (v₁ v₂ : Val) : IProp GF := iprop(⌜ValRelPure v₁ v₂⌝)

@[rocq_alias simuliris.simulang.examples.sum.sheapInv_instance_0]
scoped instance sumInv : SHeapInv GF where
  sheapInv _ _ _ := iprop(⌜True⌝)
  sheapInv_pure_prim_step _ _ _ _ _ _ _ _ := .rfl
  sheapExtRel _ := valRel

@[rocq_alias simuliris.simulang.examples.sum.sheapInvStateIndependent_instance_0]
scoped instance sumInv_stateIndependent : SHeapInvStateIndependent (GF := GF) where
  sheapInv_state_independent _ _ _ _ _ _ := .rfl

@[rocq_alias simuliris.simulang.examples.sum.inj1_enc]
def inj1_enc : Func := sl(λ: x, (#1, x))

@[rocq_alias simuliris.simulang.examples.sum.inj2_enc]
def inj2_enc : Func := sl(λ: x, (#2, x))

@[rocq_alias simuliris.simulang.examples.sum.diverge]
def diverge : Func := sl(λ: x, &(.call sl(diverge) sl(x)))

@[rocq_alias simuliris.simulang.examples.sum.mul2_source]
def mul2_source : Func :=
  sl(λ: x, match: x with InjL x => x * #2 | InjR x => x + #2 end)

@[rocq_alias simuliris.simulang.examples.sum.mul2_target]
def mul2_target : Func :=
  sl(λ: x, if: &(.fst sl(x)) = #1 then &(.snd sl(x)) * #2
           else if: &(.fst sl(x)) = #2 then &(.snd sl(x)) + #2
           else &(.call sl(diverge) sl(#())))

@[rocq_alias simuliris.simulang.examples.sum.source_prog]
def sourceProg : SimpLang.Prog :=
  (((∅ : SimpLang.Prog).insert (Ident.ofString "mul2") mul2_source).insert
    (Ident.ofString "diverge") diverge).insert (Ident.ofString "inj1_enc") inj1_enc

@[rocq_alias simuliris.simulang.examples.sum.target_prog]
def targetProg : SimpLang.Prog :=
  ((∅ : SimpLang.Prog).insert (Ident.ofString "mul2") mul2_target).insert
    (Ident.ofString "diverge") diverge

@[rocq_alias simuliris.simulang.examples.sum.mul2_sim]
theorem mul2_sim (π : ThreadId) :
    ⊢ ∀ vₜ vₛ, valRel vₜ vₛ -∗
      sim (Λ := simpLang) valRel π (applyFunc mul2_target vₜ) (applyFunc mul2_source vₛ) := by
  unfold valRel mul2_target mul2_source applyFunc
  iintro %vₜ %vₛ %hv
  simpl_subst
  sim_pures
  discr_source
  · cases hv with
    | injL h =>
      source_pures
      to_sim
      sim_finish
      discr_source
      cases h
      sim_pures
      sim_val
      ipureintro
      exact .lit _
  · cases hv with
    | injR h =>
      source_pures
      to_sim
      sim_finish
      discr_source
      cases h
      sim_pures
      sim_val
      ipureintro
      exact .lit _

@[rocq_alias simuliris.simulang.examples.sum.source_client]
def sourceClient : Func := sl(λ: x, &(.call sl(f#"mul2") (.injL sl(x))))

@[rocq_alias simuliris.simulang.examples.sum.target_client]
def targetClient : Func :=
  sl(λ: x, &(.call sl(f#"mul2") (.call sl(f#"inj1_enc") sl(x))))

@[rocq_alias simuliris.simulang.examples.sum.client_sim]
theorem client_sim (n : Int) (π : ThreadId) :
    ⊢ Ident.ofString "target_client" @ₜ targetClient -∗
      Ident.ofString "source_client" @ₛ sourceClient -∗
      Ident.ofString "inj1_enc" @ₜ inj1_enc -∗
      sim (Λ := simpLang) valRel π (.call sl(f#"target_client") sl(#n))
        (.call sl(f#"source_client") sl(#n)) := by
  iintro Htarget Hsource Hinj
  target_call
  unfold targetClient applyFunc
  simpl_subst
  target_call
  source_call
  unfold inj1_enc sourceClient applyFunc
  simpl_subst
  sim_pures
  to_sim
  iapply sim_call π _ _ sv((#1, #n)) (.injL sv(#n)) _ _ rfl rfl $$ []
  · apply pure_intro
    exact ValRelPure.injL (.lit _)
  iintro %u %v H
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  iexact H

end Simuliris.SimuLang.Examples.Sum
