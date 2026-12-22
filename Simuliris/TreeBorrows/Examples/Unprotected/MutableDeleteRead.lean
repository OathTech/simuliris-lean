/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/unprotected/mutable_delete_read.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Replacing a read of a mutable reference with the earlier store. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.unprotected.mutable_delete_read.unprot_mutable_delete_read_unopt]
def unprotMutableDeleteReadUnopt : Expr :=
  tb(let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .mutRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) ;;
    *{sizeofScalar} x <- #[.int 42] ;;
    ~(.call (.val [.fnPtr (Ident.ofString "g")]) (.val [])) ;;
    let: v := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.free tb(x)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.unprotected.mutable_delete_read.unprot_mutable_delete_read_opt]
def unprotMutableDeleteReadOpt : Expr :=
  tb(let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .mutRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) ;;
    *{sizeofScalar} x <- #[.int 42] ;;
    let: v := #[.int 42] in
    ~(.call (.val [.fnPtr (Ident.ofString "g")]) (.val [])) ;;
    ~(.free tb(x)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.unprotected.mutable_delete_read.unprot_mutable_delete_read]
theorem unprotMutableDeleteRead : ⊢ logRel unprotMutableDeleteReadOpt unprotMutableDeleteReadUnopt := by
  unfold unprotMutableDeleteReadOpt unprotMutableDeleteReadUnopt newPlace retagPlace sizeofScalar
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  source_bind (newPlace _ _)
  iapply sourceRed_safe_reach (Λ := borLang) _ _ _ _
    (fun P σ => newPlace_safe_reach P σ 1 rs)
  iintro %h
  obtain ⟨vs, rfl, hsize⟩ := h
  obtain ⟨vs, rfl⟩ := List.length_eq_one_iff.mp hsize
  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hv⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hv
  obtain ⟨vt, rfl⟩ := List.length_eq_one_iff.mp hlen
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  sim_expr_simpl
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local 1 [vt] [vs] π _ $$ %rfl
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  have hread (z : Int) (s : Scalar) : readRange z 1 (listToHeaplet [s] z) = some [s] := by
    rw [read_range_heaplet_to_list z z 1 _ (Int.le_refl _), Int.sub_self]
    rfl
  have hwrite (z : Int) (s v : Scalar) : writeRange z z [s] [v] = some [s] := by
    rw [writeRange, ite_eq_left ⟨Int.le_refl _, Int.le_refl _⟩, Int.sub_self]
    rfl
  target_apply (.copy _) using target_copy_local [vt] [vt] 1 l l t _ (hread ..) rfl $$ Htag Ht
    as Ht Htag
  source_apply (.copy _) using source_copy_local [vs] [vs] 1 l l t π _ (hread ..) rfl $$ Htag Hs
    as Hs Htag
  sim_bind (.retag _ _ _ _ _ _) (.retag _ _ _ _ _ _)
  discr_source
  rename_i c' ot i he _
  cases he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %he, #Hsc⟩
  cases he
  icases scRel_ptr_source $$ Hsc with ⟨%he, Htagged⟩
  subst vt
  iapply sim_retag_default 1 i i ot 0 .mutRef (.unq .res) .tyFrz π _ rfl $$ Hsc
  iintro %ti %vₜ %vₛ %hvt %hvs #Hvr Hti Hit His
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · iapply (rrel_valueRel ..).mpr
    iapply valueRel_empty
  iintro %rt' %rs' -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_finish
  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  target_pures
  ihave Hval : valueRel [.int 42] [.int 42] $$ []
  · iapply valueRel_int
  sim_apply (.write _ _) (.write _ _) using sim_write_activate_unprotected π i ti 1 .res [a] [b]
    [.int 42] [.int 42] _ rfl rfl $$ Hti Hit His Hval as Hti Hit His
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · iapply (rrel_valueRel ..).mpr
    iapply valueRel_empty
  iintro %rt₂ %rs₂ -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_in_simulation [.int 42] [.int 42] [.int 42] 1 i i ti π _ (.unq .act)
    (by decide) (hread ..) rfl $$ [] Hti His
  · unfold willReadInSimulation
    iapply valueRel_int
  iintro %vres His Hti Hres
  source_pures
  source_finish
  sim_pures
  sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  iapply (rrel_valueRel ..).mpr
  iexact Hres

@[rocq_alias simuliris.tree_borrows.examples.unprotected.mutable_delete_read.unprot_mutable_delete_read_ctx]
theorem unprotMutableDeleteRead_ctx : CtxRef unprotMutableDeleteReadOpt unprotMutableDeleteReadUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact unprotMutableDeleteRead

end Simuliris.TreeBorrows.Examples
