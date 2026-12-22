/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/unprotected/shared_delete_read_escaped.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Reusing a read after passing the pointer to an unknown closure. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped.unprot_shared_delete_read_escaped_unopt]
def unprotSharedDeleteReadEscapedUnopt : Expr :=
  tb(let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    let: val := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.conc tb(f_closure_env) (.copy tb(x)))) ;;
    let: v := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.free tb(x)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped.unprot_shared_delete_read_escaped_opt]
def unprotSharedDeleteReadEscapedOpt : Expr :=
  tb(let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    let: val := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.conc tb(f_closure_env) (.copy tb(x)))) ;;
    let: v := val in
    ~(.free tb(x)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped.unprot_shared_delete_read_escaped]
theorem unprotSharedDeleteReadEscaped : ⊢ logRel unprotSharedDeleteReadEscapedOpt unprotSharedDeleteReadEscapedUnopt := by
  unfold unprotSharedDeleteReadEscapedOpt unprotSharedDeleteReadEscapedUnopt newPlace retagPlace sizeofScalar
  log_rel
  iintro %ft %fs #Henv %rt %rs #Hrel !> %π -
  sim_pures
  simp only [subst_result]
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
  iapply sim_retag_default 1 i i ot 0 .shrRef .pub .tyFrz π _ rfl $$ Hsc
  iintro %ti %vₜ %vₛ %hvt %hvs #Hvr Hti Hit His
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  target_pures
  target_finish
  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_finish
  sim_bind (.copy _) (.copy _)
  sim_pures
  iapply sim_copy [a] [b] [a] [b] 1 i i ti π .pub _ (by decide) (hread ..) (hread ..) rfl
    $$ Hti His Hit
  iintro %vrₛ %vrₜ His Hit #Hti He
  sim_pures
  iapply simExpr_base (Λ := borLang)
  sim_pures

  target_apply (.copy _) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  sim_pures
  simp only [subst_result]
  source_bind (.conc _ _)
  rw [← show ofResult (.val [.ptr i ti]) = Expr.val [.ptr i ti] from rfl]
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_conc fs (.val [.ptr i ti]) P σ)
  iintro %h
  obtain ⟨vₛ, v, rfl, hv⟩ := h
  cases hv
  cases ft
  case place =>
    iexfalso
    dsimp only [rrel]
    iexact Henv
  rename_i vₜ
  dsimp only [rrel]
  source_pures
  to_sim
  sim_pures
  rw [← show ofResult (.val (vₜ ++ [.ptr i ti])) = Expr.val (vₜ ++ [.ptr i ti]) from rfl,
    ← show ofResult (.val (vₛ ++ [.ptr i ti])) = Expr.val (vₛ ++ [.ptr i ti]) from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val _) (.val _) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_app_wand $$ Henv
    iapply BigSepL2.bigSepL2_singleton.mpr
    dsimp only [scRel]
    iframe Hti
    isplit <;> exact pure_intro rfl
  iintro %rt' %rs' -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  ihave Hread := sim_into_read_for_simulation vrₜ vrₛ [a] [b] i ti $$ Hvr He
  iapply source_copy_in_simulation [b] [b] vrₜ 1 i i ti π _ .pub
    (by decide) (hread ..) rfl $$ Hread Hti His
  iintro %vres His - Hres
  source_pures
  source_finish
  sim_pures
  sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  iexact Hres

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped.unprot_shared_delete_read_escaped_ctx]
theorem unprotSharedDeleteReadEscaped_ctx : CtxRef unprotSharedDeleteReadEscapedOpt unprotSharedDeleteReadEscapedUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact unprotSharedDeleteReadEscaped

end Simuliris.TreeBorrows.Examples
