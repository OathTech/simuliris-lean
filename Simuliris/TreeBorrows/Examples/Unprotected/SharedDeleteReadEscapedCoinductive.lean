/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/unprotected/shared_delete_read_escaped_coinductive.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.PrimitiveLaws
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Unrolling the first test and reusing the shared read throughout the loop. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped_coinductive.unprot_shared_delete_read_escaped_coinductive_unopt]
def unprotSharedDeleteReadEscapedCoinductiveUnopt : Expr :=
  tb(let: i := ~(.proj tb(p) tb(#[.int 0])) in
    let: env := ~(.proj tb(p) tb(#[.int 1])) in
    let: fn := ~(.proj tb(p) tb(#[.int 2])) in
    let: envG := ~(.proj tb(p) tb(#[.int 3])) in
    let: fnG := ~(.proj tb(p) tb(#[.int 4])) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    while: ~(.call tb(fn) (.conc tb(env) (.copy tb(*{sizeofScalar} x)))) do
      ~(.call tb(fnG) (.conc tb(envG) (.copy tb(*{sizeofScalar} x))))
    od ;;
    ~(.free tb(x)) ;;
    #[.int 42])

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped_coinductive.unprot_shared_delete_read_escaped_coinductive_opt]
def unprotSharedDeleteReadEscapedCoinductiveOpt : Expr :=
  tb(let: i := ~(.proj tb(p) tb(#[.int 0])) in
    let: env := ~(.proj tb(p) tb(#[.int 1])) in
    let: fn := ~(.proj tb(p) tb(#[.int 2])) in
    let: envG := ~(.proj tb(p) tb(#[.int 3])) in
    let: fnG := ~(.proj tb(p) tb(#[.int 4])) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .default tb(#[.callId 0])) ;;
    let: r := ~(.copy tb(*{sizeofScalar} x)) in
    while: ~(.call tb(fn) (.conc tb(env) tb(r))) do
      ~(.call tb(fnG) (.conc tb(envG) tb(r)))
    od ;;
    ~(.free tb(x)) ;;
    #[.int 42])

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped_coinductive.unprot_shared_delete_read_escaped_coinductive]
theorem unprotSharedDeleteReadEscapedCoinductive : ⊢ logRel unprotSharedDeleteReadEscapedCoinductiveOpt unprotSharedDeleteReadEscapedCoinductiveUnopt := by
  unfold unprotSharedDeleteReadEscapedCoinductiveOpt unprotSharedDeleteReadEscapedCoinductiveUnopt newPlace retagPlace sizeofScalar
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
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local 1 [t0] [s0] π _ $$ %rfl
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  have hread (z : Int) (s : Scalar) : readRange z 1 (listToHeaplet [s] z) = some [s] := by
    rw [read_range_heaplet_to_list z z 1 _ (Int.le_refl _), Int.sub_self]
    rfl
  have hwrite (z : Int) (s v : Scalar) : writeRange z z [s] [v] = some [s] := by
    rw [write_range_to_to_list z z [s] [v] ⟨Int.le_refl _, Int.le_refl _⟩, Int.sub_self]
    rfl
  target_apply (.copy _) using target_copy_local [t0] [t0] 1 l l t _ (hread ..) rfl $$ Htag Ht
    as Ht Htag
  source_apply (.copy _) using source_copy_local [s0] [s0] 1 l l t π _ (hread ..) rfl $$ Htag Hs
    as Hs Htag
  simp only [valueRel, BigSepL2.bigSepL2_cons.to_eq]
  icases Hvr with ⟨#H0, #H1, #H2, #H3, #H4, -⟩
  sim_bind (.retag _ _ _ _ _ _) (.retag _ _ _ _ _ _)
  discr_source
  rename_i c' ot i he _
  cases he
  icases scRel_ptr_source $$ H0 with ⟨%he, Htagged⟩
  subst t0
  iapply sim_retag_default 1 i i ot 0 .shrRef .pub .tyFrz π _ rfl $$ H0
  iintro %ti %vₜ %vₛ %hvt %hvs #Hvx Hti Hit His
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs

  -- Unroll the source first, so the initial test supplies a paired read.
  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  source_while
  source_pures
  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  sim_bind (.copy _) (.copy _)
  sim_pures
  iapply sim_copy [a] [b] [a] [b] 1 i i ti π .pub _ (by decide) (hread ..) (hread ..) rfl
    $$ Hti His Hit
  iintro %vrₛ %vrₜ His Hit #Hti #He
  sim_pures
  iapply simExpr_base (Λ := borLang)
  haveI : Persistent (willReadInSimulation (GF := GF) [b] vrₜ i ti) := by
    unfold willReadInSimulation
    infer_instance
  ihave #Hfuture := sim_into_read_for_simulation vrₜ vrₛ [a] [b] i ti $$ Hvx He
  ihave #Hnow := sim_read_result_value_rel vrₜ vrₛ [a] [b] $$ Hvx He
  sim_pures
  target_while
  sim_pures

  source_bind (.call _ _)
  discr_source
  rename_i fn he
  cases he
  icases scRel_fnPtr_source $$ H2 with %he
  subst t2
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  rw [← show ofResult (.val ([t1] ++ vrₜ)) = Expr.val ([t1] ++ vrₜ) from rfl,
    ← show ofResult (.val ([s1] ++ vrₛ)) = Expr.val ([s1] ++ vrₛ) from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call fn (.val _) (.val _) as
  · dsimp only [rrel]
    simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
    iframe H1 Hnow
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
    sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
    sim_pures
    sim_val
    imodintro
    isplit
    · itrivial
    dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_cons.mpr
    isplit
    · exact pure_intro rfl
    iapply BigSepL2.bigSepL2_nil.mpr
    itrivial

  iapply sourceRed_base (Λ := borLang)
  imodintro
  source_case
  target_case
  sim_pures
  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_in_simulation [b] [b] vrₜ 1 i i ti π _ .pub
    (by decide) (hread ..) rfl $$ Hfuture Hti His
  iintro %vrₛ₀ His - #Hread₀
  source_pures
  source_finish
  sim_pures

  source_bind (.call _ _)
  discr_source
  rename_i fnG he
  cases he
  icases scRel_fnPtr_source $$ H4 with %he
  subst t4
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  rw [← show ofResult (.val ([t3] ++ vrₜ)) = Expr.val ([t3] ++ vrₜ) from rfl,
    ← show ofResult (.val ([s3] ++ vrₛ₀)) = Expr.val ([s3] ++ vrₛ₀) from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call fnG (.val _) (.val _) as
  · dsimp only [rrel]
    simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
    iframe H3 Hread₀
  iintro %rt %rs #Hbody
  sim_pures

  -- Once the first iteration is complete only the local and public heaplets
  -- and the local tag need to be threaded through the loop.
  sim_bind (.while_ _ _) (.while_ _ _)
  let inv : IProp GF := iprop(
    l ↦s∗[.local_]{t} [.ptr i ti] ∗ l ↦t∗[.local_]{t} [.ptr i ti] ∗ t $$ᵏ .local_ ∗
    i ↦s∗[.pub]{ti} [b] ∗ i ↦t∗[.pub]{ti} [a])
  iapply sim_while_while inv $$ [Hs Ht Htag His Hit]
  · unfold inv
    iframe Hs Ht Htag His Hit
  unfold inv
  iintro !> ⟨Hs, Ht, Htag, His, Hit⟩
  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_in_simulation [b] [b] vrₜ 1 i i ti π _ .pub
    (by decide) (hread ..) rfl $$ Hfuture Hti His
  iintro %vrₛ₁ His - #Hread₁
  source_pures
  source_finish
  sim_pures

  source_bind (.call _ _)
  discr_source
  rename_i fn' he
  cases he
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  rw [← show ofResult (.val ([t1] ++ vrₜ)) = Expr.val ([t1] ++ vrₜ) from rfl,
    ← show ofResult (.val ([s1] ++ vrₛ₁)) = Expr.val ([s1] ++ vrₛ₁) from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call fn (.val _) (.val _) as
  · dsimp only [rrel]
    simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
    iframe H1 Hread₁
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
    sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
    sim_pures
    sim_val
    imodintro
    isplit
    · itrivial
    dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_cons.mpr
    isplit
    · exact pure_intro rfl
    iapply BigSepL2.bigSepL2_nil.mpr
    itrivial
  · source_case
    target_case
    sim_pures
    source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
      (hread ..) rfl $$ Htag Hs as Hs Htag
    source_pures
    source_bind (.copy _)
    iapply source_copy_in_simulation [b] [b] vrₜ 1 i i ti π _ .pub
      (by decide) (hread ..) rfl $$ Hfuture Hti His
    iintro %vrₛ₂ His - #Hread₂
    source_pures
    source_finish
    sim_pures

    source_bind (.call _ _)
    discr_source
    rename_i fnG' he
    cases he
    iapply sourceRed_base (Λ := borLang)
    imodintro
    to_sim
    rw [← show ofResult (.val ([t3] ++ vrₜ)) = Expr.val ([t3] ++ vrₜ) from rfl,
      ← show ofResult (.val ([s3] ++ vrₛ₂)) = Expr.val ([s3] ++ vrₛ₂) from rfl]
    sim_apply (.call _ _) (.call _ _) using sim_call fnG (.val _) (.val _) as
    · dsimp only [rrel]
      simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
      iframe H3 Hread₂
    iintro %rt %rs #Hbody'
    sim_pures
    iapply simExpr_base (Λ := borLang)
    iright
    isplit
    · exact pure_intro rfl
    isplit
    · exact pure_intro rfl
    iframe Hs Ht Htag His Hit

@[rocq_alias simuliris.tree_borrows.examples.unprotected.shared_delete_read_escaped_coinductive.unprot_shared_delete_read_escaped_coinductive_ctx]
theorem unprotSharedDeleteReadEscapedCoinductive_ctx : CtxRef unprotSharedDeleteReadEscapedCoinductiveOpt unprotSharedDeleteReadEscapedCoinductiveUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact unprotSharedDeleteReadEscapedCoinductive

end Simuliris.TreeBorrows.Examples
