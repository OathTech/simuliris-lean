/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/coinductive.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.StackedBorrows.PrimitiveLaws
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Adequacy
public import Simuliris.StackedBorrows.Examples.Lib

/-! Moving a shared read out of a loop with two function environments. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.stacked_borrows.examples.coinductive.loop_unopt]
def loopUnopt : Expr :=
  sb(let: i := ~(.proj sb(p) sb(#[.int 0])) in
    let: env := ~(.proj sb(p) sb(#[.int 1])) in
    let: fn := ~(.proj sb(p) sb(#[.int 2])) in
    let: envG := ~(.proj sb(p) sb(#[.int 3])) in
    let: fnG := ~(.proj sb(p) sb(#[.int 4])) in
    let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .default sb(#[.callId 0])) ;;
    while: ~(.call sb(fn) (.conc sb(env) (.copy sb(*{int} x)))) do
      ~(.call sb(fnG) sb(envG))
    od ;;
    ~(.free sb(x)) ;;
    #[.int 42])

@[rocq_alias simuliris.stacked_borrows.examples.coinductive.loop_opt]
def loopOpt : Expr :=
  sb(let: i := ~(.proj sb(p) sb(#[.int 0])) in
    let: env := ~(.proj sb(p) sb(#[.int 1])) in
    let: fn := ~(.proj sb(p) sb(#[.int 2])) in
    let: envG := ~(.proj sb(p) sb(#[.int 3])) in
    let: fnG := ~(.proj sb(p) sb(#[.int 4])) in
    let: x := ~(newPlace sbt(& int) sb(i)) in
    ~(retagPlace sb(x) (.refPtr .immutable) sbt(int) .default sb(#[.callId 0])) ;;
    let: r := ~(.copy sb(*{int} x)) in
    while: ~(.call sb(fn) (.conc sb(env) sb(r))) do
      ~(.call sb(fnG) sb(envG))
    od ;;
    ~(.free sb(x)) ;;
    #[.int 42])

@[rocq_alias simuliris.stacked_borrows.examples.coinductive.loop_opt1]
theorem loop_opt1 : ⊢ logRel loopOpt loopUnopt := by
  unfold loopOpt loopUnopt newPlace retagPlace
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  source_bind (.proj _ _)
  cases rs
  case place =>
    dsimp only [ofResult]
    discr_source
    contradiction
  rename_i vs
  dsimp only [ofResult]
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 0] P σ)
  iintro %h
  obtain ⟨k, s0, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 1] P σ)
  iintro %h
  obtain ⟨k, s1, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 2] P σ)
  iintro %h
  obtain ⟨k, s2, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 3] P σ)
  iintro %h
  obtain ⟨k, s3, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 4] P σ)
  iintro %h
  obtain ⟨k, s4, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hvr⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hvr
  rcases vt with _|⟨t0, _|⟨t1, _|⟨t2, _|⟨t3, _|⟨t4, vt⟩⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  to_sim
  sim_expr_simpl
  iterate 5
    target_proj
    target_let
  sim_pures
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local sbt(& int) [t0] [s0] π _ $$ %rfl
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  target_apply (.copy _) using target_copy_local _ _ _ _ _ ht $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ _ _ _ _ π hs $$ Htag Hs as Hs Htag
  simp only [valueRel, BigSepL2.bigSepL2_cons.to_eq]
  icases Hvr with ⟨#H0, #H1, #H2, #H3, #H4, -⟩
  sim_bind (.retag _ _ _ _ _) (.retag _ _ _ _ _)
  discr_source
  rename_i c ot i he _
  cases he
  icases scRel_ptr_source $$ H0 with ⟨%heq, Htagged⟩
  subst t0
  iapply sim_retag_default .immutable sbt(int) i i 0 ot π _
    (by rw [tsize.eq_1]; decide) (by change isFreeze sbt(int) = true; rw [isFreeze.eq_1]) $$ H0
  iintro %ti %vx %vy %hvt %hvs #Hvx Hti Hit His -
  iapply simExpr_base (Λ := borLang)
  have hn : [Scalar.ptr i (.tagged ti)].length = tsize sbt(& int) := ht
  target_apply (.write _ _) using target_write_local _ _ _ _ _ _ ht hn $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ _ _ _ _ π hs hn $$ Htag Hs as Hs Htag
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ _ _ _ _ hn $$ Htag Ht as Ht Htag
  target_pures
  target_bind (.copy _)
  iapply target_copy_deferred _ _ _ _ _ _ hvt $$ Hti Hit
  iintro %vx' Hdef Hit Hti
  target_finish
  sim_pures

  sim_bind (.while_ _ _) (.while_ _ _)
  let inv : IProp GF := iprop(
    l ↦s∗[.local_]{t} [.ptr i (.tagged ti)] ∗
    l ↦t∗[.local_]{t} [.ptr i (.tagged ti)] ∗ t $$ᵏ .local_ ∗
    deferredRead vx vx' i ti ∗
    i ↦s∗[.pub]{ti} vy ∗ i ↦t∗[.pub]{ti} vx ∗ ti $$ᵏ .pub)
  iapply sim_while_while inv $$ [Hs Ht Htag Hdef His Hit Hti]
  · unfold inv
    iframe Hs Ht Htag Hdef His Hit Hti
  unfold inv
  haveI : Persistent (deferredRead (GF := GF) vx vx' i ti) := by
    unfold deferredRead tagTaintedFor
    infer_instance
  iintro !> ⟨Hs, Ht, Htag, #Hdef, His, Hit, Hti⟩
  source_apply (.copy (.place _ _ _)) using source_copy_local _ _ _ _ _ π hn $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_resolve_deferred _ _ _ _ _ _ _ _ π hvs $$ Hti His Hdef Hvx
  iintro %vy' #Hv' His Hti
  source_finish
  sim_pures
  source_bind (.call _ _)
  discr_source
  rename_i fn he
  cases he
  icases scRel_fnPtr_source $$ H2 with %ht2
  subst t2
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  rw [← show ofResult (.val ([t1] ++ vx')) = Expr.val ([t1] ++ vx') from rfl,
      ← show ofResult (.val ([s1] ++ vy')) = Expr.val ([s1] ++ vy') from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call fn (.val _) (.val _) as
  · iapply (rrel_valueRel ..).mpr
    simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
    iframe H1 Hv'
  iintro %rt %rs #Hres

  source_bind (.case_ _ _)
  cases rs
  case place =>
    dsimp only [ofResult]
    discr_source
    contradiction
  rename_i vals
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => safe_implies_match_val (.val vals) _ P σ)
  iintro %h
  obtain ⟨j, es, he, hj, hlook⟩ := h
  cases he
  icases rrel_value_source $$ Hres with ⟨%v, %he, #Hvi⟩
  subst rt
  icases valueRel_singleton_source $$ Hvi with ⟨%sc, %hsc, #Hsc⟩
  subst v
  icases scRel_int_source $$ Hsc with %he
  subst sc
  iclear Hres Hvi Hsc
  have hz : j.toNat = 0 ∨ j.toNat = 1 := by
    match h : j.toNat with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | _ + 2 => rw [h] at hlook; contradiction
  clear hlook
  have hz' : j = 0 ∨ j = 1 := by omega
  clear hz
  rcases hz' with rfl|rfl
  · source_case
    target_case
    sim_pures
    iapply simExpr_base (Λ := borLang)
    ileft
    sim_pures
    sim_apply (.free _) (.free _) using sim_free_local _ _ _ _ _ _ π hn hn $$ Htag Ht Hs as Htag
    sim_pures
    sim_val
    imodintro
    isplit
    · itrivial
    iapply (rrel_valueRel ..).mpr
    iapply (valueRel_singleton ..).mpr
    exact pure_intro rfl
  · source_case
    target_case
    sim_pures
    source_bind (.call _ _)
    discr_source
    rename_i fnG he
    cases he
    icases scRel_fnPtr_source $$ H4 with %ht4
    subst t4
    iapply sourceRed_base (Λ := borLang)
    imodintro
    to_sim
    rw [← show ofResult (.val [t3]) = Expr.val [t3] from rfl,
        ← show ofResult (.val [s3]) = Expr.val [s3] from rfl]
    sim_apply (.call _ _) (.call _ _) using sim_call fnG (.val _) (.val _) as
    · iapply (rrel_valueRel ..).mpr
      unfold valueRel
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitr
      · iexact H3
      iapply BigSepL2.bigSepL2_nil.mpr
      itrivial
    iintro %rt %rs #Hres
    sim_pures
    iapply simExpr_base (Λ := borLang)
    iright
    iframe Ht Hit Hs Htag His Hti Hdef
    isplit
    · exact pure_intro rfl
    exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.examples.coinductive.sim_loop_ctx]
theorem sim_loop_ctx : CtxRef loopOpt loopUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact loop_opt1

end Simuliris.StackedBorrows.Examples
