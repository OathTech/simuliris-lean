/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/globalbij.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.GenValRel

/-! Global variables are related by the chosen location relation.
Only globals present in the source require related target locations. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Iris Iris.BI BigSepS

section GlobalBij
variable {GF : BundledGFunctors} [gs : SHeapGS GF] [inv : SHeapInv GF]
variable (R : Loc → Loc → IProp GF) [∀ t s, Persistent (R t s)]
variable (threadOwn : ThreadId → IProp GF)
local stepindex Nat
local bi (IProp GF)
local notation "vrel" => genValRel R
local notation "lrel" => genLogRel (Λ := simpLang) vrel threadOwn

@[rocq_alias simuliris.simulang.globalbij.globalbij_interp]
def globalbijInterp : IProp GF :=
  iprop(∃ gsₜ gsₛ : GSet Ident, ⌜gsₛ ⊆ gsₜ⌝ ∗ targetGlobals gsₜ ∗ sourceGlobals gsₛ ∗
    [∗set] g ∈ gsₛ, R (globalLoc g) (globalLoc g))

@[rocq_alias simuliris.simulang.globalbij.globalbij_interp_persistent]
instance globalbijInterp_persistent {GF : BundledGFunctors} [SHeapGS GF]
    (R : Loc → Loc → IProp GF) [∀ t s, Persistent (R t s)] : Persistent (globalbijInterp R) := by
  unfold globalbijInterp
  infer_instance

@[rocq_alias simuliris.simulang.globalbij.sheap_inv_contains_globalbij]
def SHeapInvContainsGlobalbij : Prop :=
  ∀ Pₛ σₛ Tₛ, ⊢ sheapInv Pₛ σₛ Tₛ -∗ globalbijInterp R

@[rocq_alias simuliris.simulang.globalbij.source_red_global']
theorem sourceRed_global' (n : Ident) (Ψ : Expr → IProp GF) (π : ThreadId)
    (hr : SHeapInvContainsGlobalbij R) :
    ⊢ (targetGlobal n -∗ sourceGlobal n -∗ R (globalLoc n) (globalLoc n) -∗
        sourceRed (Λ := simpLang) sl(#(globalLoc n)) π Ψ) -∗
      sourceRed (Λ := simpLang) (.globalVar n) π Ψ := by
  iintro Hred
  iapply sourceRed_updateSI (Λ := simpLang)
  unfold updateSI
  dsimp only [stateInterp, sheapGS_simulirisGS]
  iintro %Pt %σt %Ps %σs %Ts ⟨HPt, HPs, Ht, Hs, Hinv⟩
  ihave #Hbij := hr Ps σs Ts $$ Hinv
  iframe HPt HPs Ht Hs Hinv
  imodintro
  unfold globalbijInterp
  icases Hbij with ⟨%gt, %gs', %hsub, #Hgt, #Hgs, #Hrel⟩
  iapply sourceRed_global
  iintro #Hgₛ
  ihave %hin := heapGlobal_in gs.sheapG_heapSource gs' n $$ Hgs Hgₛ
  ihave #Hgₜ := heapGlobal_intro gs.sheapG_heapTarget n gt (hsub n hin) $$ Hgt
  iapply Hred $$ Hgₜ Hgₛ
  iapply bigSepS_elem_of hin $$ Hrel

@[rocq_alias simuliris.simulang.globalbij.sim_global_var]
theorem sim_global_var (x : Ident) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (hr : SHeapInvContainsGlobalbij R) :
    ⊢ (∀ (t s : Loc), R t s -∗ Φ sl(#t) sl(#s)) -∗
      simExpr (Λ := simpLang) Φ π (.globalVar x) (.globalVar x) := by
  iintro Hs
  to_source
  iapply sourceRed_global' R x _ π hr
  iintro #Hgₜ #Hgₛ Hv
  source_finish
  to_target
  iapply targetRed_global $$ Hgₜ
  target_finish
  iapply simExpr_base (Λ := simpLang)
  iapply Hs $$ Hv

@[rocq_alias simuliris.simulang.globalbij.log_rel_global_var]
theorem logRel_global_var (x : Ident) (hr : SHeapInvContainsGlobalbij R) :
    ⊢ lrel (.globalVar x) (.globalVar x) := by
  unfold genLogRel
  iintro !> %π %xs #Hs Ht
  to_sim
  dsimp only [Language.substMap, simpLang, substMap]
  iapply sim_global_var R x π _ hr
  iintro %t %s Hrel
  rw [show sl(#t) = Simuliris.ofVal (Λ := simpLang) sv(#t) from rfl,
      show sl(#s) = Simuliris.ofVal (Λ := simpLang) sv(#s) from rfl]
  iapply liftPost_val (Λ := simpLang) _ sv(#t) sv(#s)
  iframe Ht
  rw [genValRel.eq_def]
  iexact Hrel

end GlobalBij
end Simuliris.SimuLang
