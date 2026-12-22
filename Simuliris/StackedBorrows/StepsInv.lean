/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_inv.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Notation
public import Simuliris.StackedBorrows.Defs

import Simuliris.StackedBorrows.StepsProgress
import Simuliris.StackedBorrows.StepsRetag

/-! Inversion of base steps. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang GMap

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_free_inv]
theorem head_free_inv (P : Prog) (l : Loc) (bor : Tag) (T : Ty) (σ σ' : State) (e' : Expr)
    (efs : List Expr) (h : BaseStep P (.free (ofResult (.place l bor T))) σ e' σ' efs) :
    ∃ α', memoryDeallocated σ.sst σ.scs l bor (tsize T) = some α' ∧
      (∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < (tsize T : Int)) ∧
      e' = sb(#[☠]) ∧ σ' = ⟨freeMem l (tsize T) σ.shp, α', σ.scs, σ.snp, σ.snc⟩ ∧ efs = [] := by
  inv_base_step
  exact ⟨_, rfl, fun _ => trivial, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_copy_inv]
theorem head_copy_inv (P : Prog) (l : Loc) (t : Tag) (T : Ty) (σ : State) (e : Expr) (σ' : State)
    (efs : List Expr) (h : BaseStep P (.copy (ofResult (.place l t T))) σ e σ' efs) :
    efs = [] ∧
    ((∃ v α', readMem l (tsize T) σ.shp = some v ∧ memoryRead σ.sst σ.scs l t (tsize T) = some α' ∧
        σ' = ⟨σ.shp, α', σ.scs, σ.snp, σ.snc⟩ ∧ e = ofResult (.val v)) ∨
      e = ofResult (.val (List.replicate (tsize T) .poison)) ∧
        memoryRead σ.sst σ.scs l t (tsize T) = none ∧ σ' = σ) := by
  inv_base_step
  · exact .inl ⟨_, _, rfl, rfl, rfl, rfl⟩
  · cases σ
    exact .inr trivial

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_write_inv]
theorem head_write_inv (P : Prog) (l : Loc) (bor : Tag) (T : Ty) (v : Value)
    (σ σ' : State) (e' : Expr) (efs : List Expr)
    (h : BaseStep P (.write (.place l bor T) (.val v)) σ e' σ' efs) :
    ∃ α', efs = [] ∧ e' = sb(#[.poison]) ∧
      σ' = ⟨writeMem l v σ.shp, α', σ.scs, σ.snp, σ.snc⟩ ∧ v.length = tsize T ∧
      (∀ i : Nat, i < v.length → l +ₗ i ∈ dom σ.shp) ∧
      memoryWritten σ.sst σ.scs l bor (tsize T) = some α' := by
  inv_base_step
  exact ⟨_, rfl, fun _ _ => trivial, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_retag_inv]
theorem head_retag_inv (P : Prog) (σ σ' : State) (e' : Expr) (efs : List Expr)
    (l : Loc) (ot : Tag) (c : CallId) (pk : PointerKind) (T : Ty) (rk : RetagKind)
    (h : BaseStep P (.retag sb(#[.ptr l ot]) sb(#[.callId c]) pk T rk) σ e' σ' efs) :
    ∃ nt α' nxtp', retag σ.sst σ.snp σ.scs c l ot rk pk T = some ((nt, α'), nxtp') ∧
      e' = sb(#[.ptr l nt]) ∧ efs = [] ∧ σ' = ⟨σ.shp, α', σ.scs, nxtp', σ.snc⟩ ∧ c ∈ σ.scs := by
  inv_base_step
  exact ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_init_call_inv]
theorem head_initCall_inv (P : Prog) (e' : Expr) (σ σ' : State) (efs : List Expr)
    (h : BaseStep P .initCall σ e' σ' efs) :
    ∃ c, c = σ.snc ∧ efs = [] ∧ e' = sb(#[.callId c]) ∧
      σ' = ⟨σ.shp, σ.sst, {σ.snc} ∪ σ.scs, σ.snp, σ.snc.succ⟩ := by
  inv_base_step
  exact ⟨_, rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_end_call_inv]
theorem head_endCall_inv (P : Prog) (e' : Expr) (σ σ' : State) (efs : List Expr) (c : CallId)
    (h : BaseStep P (.endCall sb(#[.callId c])) σ e' σ' efs) :
    c ∈ σ.scs ∧ efs = [] ∧ e' = sb(#[☠]) ∧ σ' = stateUpdCalls (fun cs => cs \ {c}) σ := by
  inv_base_step

@[rocq_alias simuliris.stacked_borrows.steps_inv.head_alloc_inv]
theorem head_alloc_inv (P : Prog) (T : Ty) (σ σ' : State) (e' : Expr) (efs : List Expr)
    (h : BaseStep P (.alloc T) σ e' σ' efs) :
    let l : Loc := (freshBlock σ.shp, 0)
    efs = [] ∧ e' = .place l (.tagged σ.snp) T ∧
    σ' = ⟨initMem l (tsize T) σ.shp, initStacks σ.sst l (tsize T) (.tagged σ.snp),
      σ.scs, σ.snp.succ, σ.snc⟩ := by
  inv_base_step

end Simuliris.StackedBorrows
