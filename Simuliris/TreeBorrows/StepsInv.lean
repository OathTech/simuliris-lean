/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/steps_inv.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.Defs

import Simuliris.TreeBorrows.StepsProgress

/-! Inversion at the seven effectful heads. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap

@[rocq_alias simuliris.tree_borrows.steps_inv.head_free_inv]
theorem head_free_inv (P : Prog) (l : Loc) (t : Tag) (sz : Nat) (σ σ' : State) (e' : Expr)
    (efs : List Expr) (h : BaseStep P (.free (ofResult (.place l t sz))) σ e' σ' efs) :
    ∃ trs', (∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < (sz : Int)) ∧ sz > 0 ∧
      TreesContain t σ.strs l.1 ∧
      applyWithinTrees (memoryDeallocate σ.scs t (l.2, sz)) l.1 σ.strs = some trs' ∧
      e' = tb(#[☠]) ∧
      σ' = ⟨freeMem l sz σ.shp, trs'.erase l.1, σ.scs, σ.snp, σ.snc⟩ ∧ efs = [] := by
  inv_base_step
  exact ⟨_, fun _ => trivial, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.steps_inv.head_copy_inv]
theorem head_copy_inv (P : Prog) (l : Loc) (bor : Tag) (sz : Nat) (σ σ' : State) (e' : Expr)
    (efs : List Expr) (h : BaseStep P (.copy (.place l bor sz)) σ e' σ' efs) :
    efs = [] ∧ ∃ trs' v', e' = .val v' ∧
      σ' = ⟨σ.shp, trs', σ.scs, σ.snp, σ.snc⟩ ∧ readMem l sz σ.shp = some v' ∧
      ((TreesContain bor σ.strs l.1 ∧
        applyWithinTrees (memoryAccess .read σ.scs bor (l.2, sz)) l.1 σ.strs = some trs' ∧ sz ≠ 0) ∨
       (sz = 0 ∧ v' = [] ∧ trs' = σ.strs)) := by
  inv_base_step
  · exact ⟨_, _, rfl, rfl, rfl, .inl ⟨rfl, by assumption⟩⟩
  · rename_i hr
    cases hr
    exact ⟨_, _, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩

@[rocq_alias simuliris.tree_borrows.steps_inv.head_write_inv]
theorem head_write_inv (P : Prog) (l : Loc) (bor : Tag) (sz : Nat) (v : Value)
    (σ σ' : State) (e' : Expr) (efs : List Expr)
    (h : BaseStep P (.write (.place l bor sz) (.val v)) σ e' σ' efs) :
    ∃ trs', efs = [] ∧ e' = tb(#[.poison]) ∧
      σ' = ⟨writeMem l v σ.shp, trs', σ.scs, σ.snp, σ.snc⟩ ∧ v.length = sz ∧
      (∀ i : Nat, i < v.length → l +ₗ i ∈ dom σ.shp) ∧
      ((TreesContain bor σ.strs l.1 ∧
        applyWithinTrees (memoryAccess .write σ.scs bor (l.2, sz)) l.1 σ.strs = some trs' ∧ sz ≠ 0) ∨
       (sz = 0 ∧ trs' = σ.strs)) := by
  inv_base_step
  · exact ⟨_, rfl, fun _ _ => trivial, .inl ⟨rfl, by assumption⟩⟩
  · exact ⟨_, rfl, fun _ _ => trivial, .inr rfl⟩

@[rocq_alias simuliris.tree_borrows.steps_inv.head_retag_inv]
theorem head_retag_inv (P : Prog) (σ σ' : State) (e' : Expr) (efs : List Expr)
    (l : Loc) (ot : Tag) (c : CallId) (pk : PointerKind) (im : InteriorMut) (sz : Nat) (rk : RetagKind)
    (h : BaseStep P (.retag tb(#[.ptr l ot]) tb(#[.callId c]) pk im sz rk) σ e' σ' efs) :
    efs = [] ∧ c ∈ σ.scs ∧ TreesContain ot σ.strs l.1 ∧
      ((retagPerm pk im rk = none ∧ σ' = σ ∧ e' = tb(#[.ptr l ot])) ∨
       (∃ trs1 trs2, e' = tb(#[.ptr l σ.snp]) ∧
         σ' = ⟨σ.shp, trs2, σ.scs, σ.snp.succ, σ.snc⟩ ∧ ¬TreesContain σ.snp σ.strs l.1 ∧
         applyWithinTrees (createChild σ.scs ot σ.snp pk im rk c) l.1 σ.strs = some trs1 ∧
         applyWithinTrees (memoryAccess .read σ.scs σ.snp (l.2, sz)) l.1 trs1 = some trs2)) := by
  inv_base_step
  · exact .inr ⟨_, _, rfl, id, rfl, by assumption⟩
  · exact .inl trivial

@[rocq_alias simuliris.tree_borrows.steps_inv.head_init_call_inv]
theorem head_initCall_inv (P : Prog) (e' : Expr) (σ σ' : State) (efs : List Expr)
    (h : BaseStep P .initCall σ e' σ' efs) :
    ∃ c, c = σ.snc ∧ efs = [] ∧ e' = tb(#[.callId c]) ∧
      σ' = ⟨σ.shp, σ.strs, {σ.snc} ∪ σ.scs, σ.snp, σ.snc.succ⟩ := by
  inv_base_step
  exact ⟨_, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.steps_inv.head_end_call_inv]
theorem head_endCall_inv (P : Prog) (e' : Expr) (σ σ' : State) (efs : List Expr) (c : CallId)
    (h : BaseStep P (.endCall tb(#[.callId c])) σ e' σ' efs) :
    ∃ trs', treesAccessAllProtectedInitialized σ.scs c σ.strs = some trs' ∧ c ∈ σ.scs ∧
      efs = [] ∧ e' = tb(#[☠]) ∧
      σ' = ⟨σ.shp, trs', σ.scs \ {c}, σ.snp, σ.snc⟩ := by
  inv_base_step
  exact ⟨_, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.steps_inv.head_alloc_inv]
theorem head_alloc_inv (P : Prog) (sz : Nat) (σ σ' : State) (e' : Expr) (efs : List Expr)
    (h : BaseStep P (.alloc sz) σ e' σ' efs) :
    let blk := freshBlock σ.shp
    sz > 0 ∧ efs = [] ∧ e' = .place (blk, 0) σ.snp sz ∧
      σ' = ⟨initMem (blk, 0) sz σ.shp, extendTrees σ.snp blk 0 sz σ.strs, σ.scs, σ.snp.succ, σ.snc⟩ := by
  inv_base_step

end Simuliris.TreeBorrows
