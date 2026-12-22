/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/opt1.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.StackedBorrows.PrimitiveLaws
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Adequacy
public import Simuliris.StackedBorrows.Examples.Lib

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Moving a mutable-reference read before unknown code. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.stacked_borrows.examples.opt1.ex1_unopt]
def ex1Unopt : Expr :=
  sb(let: x := ~(newPlace sbt(&mut int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .mutable) sbt(int) .default sb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) ;;
    *{int} x <- #[.int 42] ;;
    ~(.call (.val [.fnPtr (Ident.ofString "g")]) (.val [])) ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.free sb(x)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt1.ex1_opt]
def ex1Opt : Expr :=
  sb(let: x := ~(newPlace sbt(&mut int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .mutable) sbt(int) .default sb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) ;;
    *{int} x <- #[.int 42] ;;
    let: v := #[.int 42] in
    ~(.call (.val [.fnPtr (Ident.ofString "g")]) (.val [])) ;;
    ~(.free sb(x)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt1.sim_opt1]
theorem sim_opt1 : ⊢ logRel ex1Opt ex1Unopt := by
  unfold ex1Opt ex1Unopt newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  source_bind (newPlace _ _)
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
  rename_i c ot i he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %hv, #Hsc⟩
  subst vt
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htagged⟩
  subst sc
  have hp : [Scalar.ptr i ot].length = tsize sbt(&mut int) := hs
  iapply sim_retag_default .mutable sbt(int) i i 0 ot π _ (by rw [tsize.eq_1]; decide) trivial $$ Hsc
  iintro %ti %vt %vs %hvt %hvs - Hti Hit His -
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(&mut int) := hp
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ hp hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hp hn $$ Htag Hs as Hs Htag
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel]
    iapply valueRel_empty
  iintro %rt %rs -
  sim_pures

  target_apply (.copy _) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  sim_pures
  sim_apply (.write _ _) (.write _ _) using sim_write_unique_unprotected π i ti sbt(int) vt vs
    _ _ _ hvt hvs $$ Hti Hit His as Hti Hit His
  · unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl
  sim_pures
  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel]
    iapply valueRel_empty
  iintro %rt' %rs' -
  sim_pures

  have h42 : [Scalar.int 42].length = tsize sbt(int) := by rw [tsize.eq_1]; rfl
  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_any _ _ _ _ _ _ π h42 $$ Hti His
  iintro %vs' %hvs' His Hti
  source_finish
  sim_pures

  sim_apply (.free _) (.free _) using sim_free_local _ _ _ _ _ _ π hn hn $$ Htag Ht Hs as Htag
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  rcases hvs' with rfl|rfl
  · unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl
  · simp only [List.length_singleton, List.replicate_one]
    unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro trivial

@[rocq_alias simuliris.stacked_borrows.examples.opt1.ex1_opt']
def ex1Opt' : Expr :=
  sb(let: x := ~(newPlace sbt(&mut int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .mutable) sbt(int) .default sb(#[.callId 0])) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) ;;
    *{int} x <- #[.int 42] ;;
    let: v := ~(.copy sb(*{int} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "g")]) (.val [])) ;;
    ~(.free sb(x)) ;;
    v)

@[rocq_alias simuliris.stacked_borrows.examples.opt1.sim_opt1']
theorem sim_opt1' : ⊢ logRel ex1Opt' ex1Unopt := by
  unfold ex1Opt' ex1Unopt newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  source_bind (newPlace _ _)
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
  rename_i c ot i he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %hv, #Hsc⟩
  subst vt
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htagged⟩
  subst sc
  have hp : [Scalar.ptr i ot].length = tsize sbt(&mut int) := hs
  iapply sim_retag_default .mutable sbt(int) i i 0 ot π _ (by rw [tsize.eq_1]; decide) trivial $$ Hsc
  iintro %ti %vt %vs %hvt %hvs - Hti Hit His -
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(&mut int) := hp
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ hp hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hp hn $$ Htag Hs as Hs Htag
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel]
    iapply valueRel_empty
  iintro %rt %rs -
  sim_pures

  target_apply (.copy _) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  sim_pures
  sim_apply (.write _ _) (.write _ _) using sim_write_unique_unprotected π i ti sbt(int) vt vs
    _ _ _ hvt hvs $$ Hti Hit His as Hti Hit His
  · unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl
  sim_pures

  have h42 : [Scalar.int 42].length = tsize sbt(int) := by rw [tsize.eq_1]; rfl
  target_apply (.copy (.place _ _ _)) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  target_pures
  target_bind (.copy _)
  iapply target_copy_deferred _ _ _ _ _ _ h42 $$ Hti Hit
  iintro %vt' Hdef Hit Hti
  target_finish
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel]
    iapply valueRel_empty
  iintro %rt' %rs' -
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_resolve_deferred _ _ _ _ _ _ _ _ π h42 $$ Hti His Hdef
  · unfold valueRel
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl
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

@[rocq_alias simuliris.stacked_borrows.examples.opt1.sim_opt1'_ctx]
theorem sim_opt1'_ctx : CtxRef ex1Opt' ex1Unopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact sim_opt1'

end Simuliris.StackedBorrows.Examples
