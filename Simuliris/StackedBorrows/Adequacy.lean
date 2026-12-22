/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/adequacy.v at 669e5f6.
-/
module

public import Simuliris.Logic.Satisfiable
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.Adequacy
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Tactics
public import Simuliris.StackedBorrows.ParallelSubst
public import Simuliris.StackedBorrows.PrimitiveLaws
public import Simuliris.StackedBorrows.LogRelStructural
public import Simuliris.StackedBorrows.Wf
public import Simuliris.StackedBorrows.Refl
public import Simuliris.StackedBorrows.Behavior

/-! Whole-program and open-term adequacy for Stacked Borrows. -/

@[expose] public section

namespace Simuliris.StackedBorrows

open BorLang Iris Iris.BI BigSepL2 BigSepM

local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.stacked_borrows.adequacy.sc_rel_obs]
theorem scRel_obs {GF : BundledGFunctors} [SBorGS GF] (t s : Scalar) :
    scRel t s ⊢ ⌜ObsScalar t s⌝ := by
  cases t <;> cases s <;> first | exact .rfl | exact false_elim | exact pure_intro trivial | skip
  iintro H
  icases scRel_cid_source $$ H with ⟨%he, -⟩
  cases he
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.adequacy.rrel_obs]
theorem rrel_obs {GF : BundledGFunctors} [SBorGS GF] (t s : Result) :
    rrel t s ⊢ ⌜ObsResult t s⌝ := by
  cases t <;> cases s <;> first | exact false_elim | exact pure_intro trivial | skip
  rename_i vt vs
  dsimp only [rrel, valueRel, ObsResult, ObsValue]
  induction vt generalizing vs with
  | nil =>
    cases vs with
    | nil => exact pure_intro .nil
    | cons =>
      iintro Hv
      ihave %hlen := bigSepL2_length $$ Hv
      contradiction
  | cons x xs ih =>
    cases vs with
    | nil =>
      iintro Hv
      ihave %hlen := bigSepL2_length $$ Hv
      contradiction
    | cons y ys =>
      rw [bigSepL2_cons.to_eq]
      iintro ⟨Hx, Hxs⟩
      ihave %hx := scRel_obs $$ Hx
      ihave %hxs := ih ys $$ Hxs
      exact pure_intro (.cons hx hxs)

@[rocq_alias simuliris.stacked_borrows.adequacy.prog_rel_adequacy]
theorem progRel_adequacy (GF : BundledGFunctors) [SBorGpreS GF] (pₜ pₛ : Prog)
    (hrel : isat (M := IResUR GF) iprop(∀ _gs : SBorGS GF,
      ([∗map] f ↦ fn ∈ pₜ, f @ₜ fn) -∗
      ([∗map] f ↦ fn ∈ pₛ, f @ₛ fn) ==∗
      progRel (Λ := borLang) pₜ pₛ)) :
    ProgRef pₜ pₛ := by
  apply slsls_adequacy (PROP := IProp GF) (Λ := borLang) (sat := isat)
    InitState (Ident.ofString "main") (.val [.poison]) ObsResult
  refine sat_mono _ _ ?_ hrel
  iintro Hrel %σₜ %σₛ %hi
  obtain ⟨rfl, rfl⟩ := hi
  imod sbor_init pₜ pₛ [Simuliris.ofCall (Λ := borLang) (Ident.ofString "main") (.val [.poison])]
    with ⟨%g, Hstate, Hpt, Hps, Hprogs⟩
  imod Hrel $$ %g Hpt Hps with Hrel
  imodintro
  iexists (sborGS_simulirisGS (GF := GF))
  iframe Hrel Hprogs Hstate
  dsimp only [extRel, sborGS_simulirisGS]
  isplitl
  · iapply (rrel_valueRel ..).mpr
    iapply valueRel_poison
  iintro %vₛ %vₜ Hext
  iapply rrel_obs $$ Hext

@[rocq_alias simuliris.stacked_borrows.adequacy.log_rel_adequacy]
theorem logRel_adequacy (GF : BundledGFunctors) [SBorGpreS GF] (t s : Expr)
    (hrel : ∀ _gs : SBorGS GF, ⊢ logRel t s) : CtxRef t s := by
  intro C fname x p hp hc hv
  apply progRel_adequacy GF
  apply isat_intro
  iintro %g - - !>
  iapply progRel_refl_insert (Λ := borLang)
  · imodintro
    iapply logRel_func x _ _ hv
    iapply logRel_ctx C t s hc
    iapply hrel g
  iintro !> %f %fn %hfn
  obtain ⟨arg, body⟩ := fn
  obtain ⟨hw, hvars⟩ := hp f _ hfn
  iapply logRel_func arg body body ?_
  · intro y hy
    exact hvars y ((Iris.Std.LawfulSet.mem_union.mp hy).elim id id)
  iapply logRel_refl body hw

end Simuliris.StackedBorrows
