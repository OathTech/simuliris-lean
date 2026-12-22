/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/opt3_down.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Lang
public import Simuliris.StackedBorrows.Adequacy
public import Simuliris.StackedBorrows.Examples.Lib

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Delaying a protected write until after the call. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open Iris.Std.LawfulSet (mem_union mem_singleton)
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.stacked_borrows.examples.opt3_down.ex3_down_unopt]
def ex3DownUnopt : Expr :=
  sb(let: c := ~(.initCall) in
    let: x := ~(newPlace sbt(&mut int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .mutable) sbt(int) .fnEntry sb(c)) ;;
    *{int} x <- #[.int 42] ;;
    let: v := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    *{int} x <- #[.int 13] ;;
    ~(.free sb(x)) ;;
    ~(.endCall sb(c)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt3_down.ex3_down_opt]
def ex3DownOpt : Expr :=
  sb(let: c := ~(.initCall) in
    let: x := ~(newPlace sbt(&mut int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .mutable) sbt(int) .fnEntry sb(c)) ;;
    let: v := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    *{int} x <- #[.int 13] ;;
    ~(.free sb(x)) ;;
    ~(.endCall sb(c)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt3_down.sim_opt3_down]
theorem sim_opt3_down : ⊢ logRel ex3DownOpt ex3DownUnopt := by
  unfold ex3DownOpt ex3DownUnopt newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  sim_apply .initCall .initCall using sim_init_call as %c Hcall
  sim_pures

  source_bind (newPlace _ _)
  rw [subst_result _ _ rs]
  iapply sourceRed_safe_reach (Λ := borLang) _ _ _ _
    (fun P σ => newPlace_safe_reach P σ sbt(&mut int) rs)
  iintro %h
  obtain ⟨vs, rfl, hsize⟩ := h
  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hv⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hv
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  sim_expr_simpl
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local sbt(&mut int) vt vs π _ $$ %hlen
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  target_apply (.copy _) using target_copy_local vt _ _ _ _ ht $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local vs _ _ _ _ π hs $$ Htag Hs as Hs Htag
  sim_bind (.retag _ _ _ _ _) (.retag _ _ _ _ _)
  discr_source
  rename_i c' ot i he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %hv, #Hsc⟩
  subst vt
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htagged⟩
  subst sc
  have hp : [Scalar.ptr i ot].length = tsize sbt(&mut int) := hs
  iapply sim_retag_fnentry .mutable sbt(int) i i c ∅ ot π _
    (by rw [tsize.eq_1]; decide) trivial $$ Hsc Hcall
  iintro %ti %vt %vs %hvt %hvs #Hvr Hcall Hti Hit His -
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(&mut int) := hp
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ hp hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hp hn $$ Htag Hs as Hs Htag
  sim_pures

  have h42 : [Scalar.int 42].length = tsize sbt(int) := by rw [tsize.eq_1]; rfl
  have h13 : [Scalar.int 13].length = tsize sbt(int) := by rw [tsize.eq_1]; rfl
  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_apply (.write _ _) using source_write_protected _ _ _ _ _ _ c _ π hvs h42 ?_
    $$ Hcall Hti His as His Hcall Hti
  · intro j hj
    rw [tsize.eq_1] at hj
    obtain rfl : j = 0 := by omega
    refine ⟨_, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_nil.mpr
    itrivial
  iintro %rt' %rs' Hr
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  target_pures
  target_apply (.write _ _) using target_write_protected _ _ _ _ _ c _ _ hvt h13 ?_
    $$ Hcall Hti Hit as Hit Hcall Hti
  · intro j hj
    rw [tsize.eq_1] at hj
    obtain rfl : j = 0 := by omega
    refine ⟨_, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_apply (.write _ _) using source_write_protected _ _ _ _ _ _ c _ π h42 h13 ?_
    $$ Hcall Hti His as His Hcall Hti
  · intro j hj
    rw [tsize.eq_1] at hj
    obtain rfl : j = 0 := by omega
    refine ⟨_, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  sim_pures

  sim_apply (.free _) (.free _) using sim_free_local _ _ _ _ _ _ π hn hn $$ Htag Ht Hs as Htag
  sim_pures
  to_sim
  iapply sim_protected_unprotectN _ (seqLocSet i (tsize sbt(int))) i c ti _ _ _ π _ _ _
    ?_ ?_ $$ Hcall Hti Hit His
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  · exact Std.ExtTreeMap.getElem?_insert_self
  · unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl
  iintro Hcall Hti Hit His
  iapply sim_remove_empty_calls ti _ _ c _ _ π _ ?_ ?_ $$ Hcall
  · exact Std.ExtTreeMap.getElem?_insert_self
  · rw [tsize.eq_1, List.length_singleton]
    apply Iris.Std.LawfulSet.ext
    intro x
    simp only [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_empty, and_not_self]
  iintro Hcall
  sim_bind (.endCall _) (.endCall _)
  iapply sim_endcall_own $$ [Hcall]
  · rw [GMap.erase_insert, GMap.erase_insert, GMap.erase_eq_self Std.ExtTreeMap.getElem?_empty]
    iexact Hcall
  iapply simExpr_base (Λ := borLang)
  sim_pures
  to_sim
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists rt', rs'
  isplit
  · exact pure_intro rfl
  isplit
  · exact pure_intro rfl
  dsimp only
  iframe Hr

@[rocq_alias simuliris.stacked_borrows.examples.opt3_down.sim_opt3_down_ctx]
theorem sim_opt3_down_ctx : CtxRef ex3DownOpt ex3DownUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact sim_opt3_down

end Simuliris.StackedBorrows.Examples
