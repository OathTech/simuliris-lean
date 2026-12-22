/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/opt2.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Lang
public import Simuliris.StackedBorrows.Adequacy
public import Simuliris.StackedBorrows.Examples.Lib

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Moving a shared-reference read up with a protector or a deferred read. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open Iris.Std.LawfulSet (mem_union mem_singleton)
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.stacked_borrows.examples.opt2.ex2_unopt]
def ex2Unopt : Expr :=
  sb(let: c := ~(.initCall) in
    let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .fnEntry sb(c)) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy sb(x))) ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.free sb(x)) ;;
    ~(.endCall sb(c)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt2.ex2_opt]
def ex2Opt : Expr :=
  sb(let: c := ~(.initCall) in
    let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .fnEntry sb(c)) ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy sb(x))) ;;
    ~(.free sb(x)) ;;
    ~(.endCall sb(c)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt2.sim_opt2]
theorem sim_opt2 : ⊢ logRel ex2Opt ex2Unopt := by
  unfold ex2Opt ex2Unopt newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  sim_apply .initCall .initCall using sim_init_call as %c Hcall
  sim_pures

  source_bind (newPlace _ _)
  rw [subst_result _ _ rs]
  iapply sourceRed_safe_reach (Λ := borLang) _ _ _ _
    (fun P σ => newPlace_safe_reach P σ sbt(& int) rs)
  iintro %h
  obtain ⟨vs, rfl, hsize⟩ := h
  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hv⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hv
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  sim_expr_simpl
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local sbt(& int) vt vs π _ $$ %hlen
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
  have hp : [Scalar.ptr i ot].length = tsize sbt(& int) := hs
  iapply sim_retag_fnentry .immutable sbt(int) i i c ∅ ot π _
    (by rw [tsize.eq_1]; decide) (by change isFreeze sbt(int) = true; rw [isFreeze.eq_1]) $$ Hsc Hcall
  iintro %ti %vt %vs %hvt %hvs #Hvr Hcall Hti Hit His #Hsi
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(& int) := hp
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ hp hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hp hn $$ Htag Hs as Hs Htag
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  target_pures
  target_apply (.copy _) using target_copy_protected _ _ _ _ _ _ c _ hvt ?_ $$ Hcall Hti Hit
    as Hit Hcall Hti
  · intro j hj
    rw [tsize.eq_1] at hj
    obtain rfl : j = 0 := by omega
    refine ⟨_, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  sim_pures

  target_apply (.copy _) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  sim_pures
  rw [← show ofResult (.val [.ptr i (.tagged ti)]) = Expr.val [.ptr i (.tagged ti)] from rfl]
  sim_apply (.call _ _) (.call _ _) using
    sim_call _ (.val [.ptr i (.tagged ti)]) (.val [.ptr i (.tagged ti)]) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_singleton.mpr
    iexact Hsi
  iintro %rt %rs -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_any _ _ _ _ _ _ π hvs $$ Hti His
  iintro %vs' %hvs' His Hti
  source_finish
  sim_pures

  sim_apply (.free _) (.free _) using sim_free_local _ _ _ _ _ _ π hn hn $$ Htag Ht Hs as Htag
  sim_pures
  to_sim
  iapply sim_protected_unprotectN _ (seqLocSet i (tsize sbt(int))) i c ti _ vt vs π _ _ _
    ?_ ?_ $$ Hcall Hti Hit His Hvr
  · intro j hj
    rw [hvt, tsize.eq_1] at hj
    obtain rfl : j = 0 := by omega
    rw [tsize.eq_1, seqLocSet, mem_union, mem_singleton]
    exact .inl rfl
  · exact Std.ExtTreeMap.getElem?_insert_self
  iintro Hcall Hti Hit His
  iapply sim_remove_empty_calls ti _ _ c _ _ π _ ?_ ?_ $$ Hcall
  · exact Std.ExtTreeMap.getElem?_insert_self
  · rw [hvt]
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
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  rcases hvs' with rfl|rfl
  · iexact Hvr
  unfold valueRel
  iapply (BigSepL2.bigSepL2_forall (Φ := fun _ x y => scRel x y) (fun _ _ _ => inferInstance)).mpr
  isplit
  · exact pure_intro (by rw [List.length_replicate, hvt, hvs])
  iintro %k %x %y %hx %hy
  rw [List.getElem?_replicate] at hy
  split at hy
  · cases hy
    cases x <;> exact pure_intro trivial
  · contradiction

@[rocq_alias simuliris.stacked_borrows.examples.opt2.ex2_unopt']
def ex2Unopt' : Expr :=
  sb(let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .default sb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy sb(x))) ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.free sb(x)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt2.ex2_opt']
def ex2Opt' : Expr :=
  sb(let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .default sb(#[.callId 0])) ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy sb(x))) ;;
    ~(.free sb(x)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt2.sim_opt2']
theorem sim_opt2' : ⊢ logRel ex2Opt' ex2Unopt' := by
  unfold ex2Opt' ex2Unopt' newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  source_bind (newPlace _ _)
  iapply sourceRed_safe_reach (Λ := borLang) _ _ _ _
    (fun P σ => newPlace_safe_reach P σ sbt(& int) rs)
  iintro %h
  obtain ⟨vs, rfl, hsize⟩ := h
  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hv⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hv
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  sim_expr_simpl
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local sbt(& int) vt vs π _ $$ %hlen
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  target_apply (.copy _) using target_copy_local vt _ _ _ _ ht $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local vs _ _ _ _ π hs $$ Htag Hs as Hs Htag
  sim_bind (.retag _ _ _ _ _) (.retag _ _ _ _ _)
  discr_source
  rename_i c ot i he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %hv, #Hsc⟩
  subst vt
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htagged⟩
  subst sc
  have hp : [Scalar.ptr i ot].length = tsize sbt(& int) := hs
  iapply sim_retag_default .immutable sbt(int) i i 0 ot π _
    (by rw [tsize.eq_1]; decide) (by change isFreeze sbt(int) = true; rw [isFreeze.eq_1]) $$ Hsc
  iintro %ti %vt %vs %hvt %hvs #Hvr Hti Hit His #Hsi
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(& int) := hp
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ hp hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hp hn $$ Htag Hs as Hs Htag
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  target_pures
  target_bind (.copy _)
  iapply target_copy_deferred _ _ _ _ _ _ hvt $$ Hti Hit
  iintro %vt' Hdef Hit Hti
  target_finish
  sim_pures

  target_apply (.copy _) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  sim_pures
  rw [← show ofResult (.val [.ptr i (.tagged ti)]) = Expr.val [.ptr i (.tagged ti)] from rfl]
  sim_apply (.call _ _) (.call _ _) using
    sim_call _ (.val [.ptr i (.tagged ti)]) (.val [.ptr i (.tagged ti)]) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_singleton.mpr
    iexact Hsi
  iintro %rt %rs -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_resolve_deferred _ _ _ _ _ _ _ _ π hvs $$ Hti His Hdef Hvr
  iintro %vs' Hv' His Hti
  source_finish
  sim_pures

  sim_apply (.free _) (.free _) using sim_free_local _ _ _ _ _ _ π hn hn $$ Htag Ht Hs as Htag
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  iexact Hv'

@[rocq_alias simuliris.stacked_borrows.examples.opt2.sim_opt2'_ctx]
theorem sim_opt2'_ctx : CtxRef ex2Opt' ex2Unopt' := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact sim_opt2'

end Simuliris.StackedBorrows.Examples
