/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/examples/data_races.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.NaInv.Inv
public import Simuliris.SimuLang.NaInv.ReadonlyRefl
public import Simuliris.SimuLang.NaInv.Adequacy

/-! Eliminating and hoisting loads using data race freedom. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv.Examples.DataRaces
open SimpLang Iris Iris.BI NaLocsState GMap

section DataRace
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.remove_load_s]
def remove_load_s : Expr := sl(l <- !l + !l ;; !l)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.remove_load_t]
def remove_load_t : Expr :=
  sl(let: v := !l in let: r := v + v in l <- r ;; r)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.remove_load_sim]
theorem remove_load_sim : ⊢ log_rel remove_load_t remove_load_s := by
  log_rel
  iintro %vt %vs #Hvl !> %π Hc
  source_bind (.load _ _)
  discr_source
  rename_i lₛ
  icases genValRel_loc_source $$ Hvl with ⟨%lₜ, %rfl, #Hl⟩
  iapply sourceRed_base (Λ := simpLang)
  imodintro
  to_sim
  iapply sim_bij_exploit_store π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hl Hc
  · intro P σ
    safe_reach_fill (.store _ _ _)
    safe_reach_bind (.load _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    refine safe_reach_load P lₛ v σ _ _ n (by decide) hv (safe_reach_refl _ _ _ _ ?_)
    safe_reach_bind (.load _ _)
    refine safe_reach_load P lₛ v σ _ _ n (by decide) hv (safe_reach_refl _ _ _ _ ?_)
    safe_reach_bind (.binOp .plus _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_plus _ _ P σ) ?_
    rintro ⟨⟨z, rfl⟩, -⟩
    refine safe_reach_pure (Λ := simpLang) _ _ _ _ _ _ _
      (hp := pure_binop .plus _ _ sv(#(z + z))) rfl (safe_reach_refl _ _ _ _ ?_)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, w, he, hw⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨sv(#(z + z)), rfl, w, hw⟩)
  iintro %vₜ %vₛ Hlt Hls #Hv Hc
  source_load
  source_load
  target_load
  source_bind (.binOp .plus _ _)
  discr_source
  rename_i z _ _
  icases genValRel_litint_source $$ Hv with %rfl
  sim_pures
  source_store
  to_target
  target_let
  target_binop
  target_store
  sim_pures
  source_load
  to_sim
  iapply sim_bij_release naExcl π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naExcl))
    lₛ lₜ sv(#(z + z)) sv(#(z + z)) (by simp) $$ Hl Hc Hlt Hls []
  · apply pure_intro
    rfl
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hc
  sim_val
  imodintro
  iframe Hc
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_both_s]
def hoist_load_both_s : Expr :=
  sl(let: i := ref #0 in
     let: sum := ref (!y) in
     while: !i ≠ !x do
       i <- !i + #1 ;;
       sum <- !sum + !y
     od ;;
     let: res := !sum in
     &(Free(sl(sum))) ;; &(Free(sl(i))) ;; res)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_both_t]
def hoist_load_both_t : Expr :=
  sl(let: n := !x in
     let: m := !y in
     let: i := ref #0 in
     let: sum := ref m in
     while: !i ≠ n do
       i <- !i + #1 ;;
       sum <- !sum + m
     od ;;
     let: res := !sum in
     &(Free(sl(sum))) ;; &(Free(sl(i))) ;; res)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.int_is_unboxed]
theorem int_is_unboxed (z : Int) : ValIsUnboxed sv(#z) := trivial

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_both_sim]
theorem hoist_load_both_sim : ⊢ log_rel hoist_load_both_t hoist_load_both_s := by
  log_rel
  iintro %xₜ %xₛ #Hrelx %yₜ %yₛ #Hrely !> %π Hc
  source_alloc lis as Hlis Hais
  sim_pures
  source_bind (.load _ _)
  discr_source
  rename_i lxs
  icases genValRel_loc_source $$ Hrelx with ⟨%lxt, %rfl, #Hbijx⟩
  iapply sourceRed_base (Λ := simpLang)
  imodintro
  to_sim
  iapply sim_bij_exploit_load π lxt lxs _ _ _ ∅ ?_ (by simp) $$ Hbijx Hc
  · intro P σ
    safe_reach_fill (.load _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
  iintro %qx %vxt %vxs Hxt Hxs #Hvx Hc
  source_load
  source_alloc lrs as Hlrs Hars
  sim_pures
  -- The first substitution pair closes "y" in the program. The loop guard
  -- reads the second pair, closing "x".
  by_cases hy : ∃ l, yₛ = Val.lit (.loc l)
  case neg =>
    source_while
    source_bind (.load _ _)
    discr_source
    exact False.elim (hy ⟨_, rfl⟩)
  obtain ⟨lys, rfl⟩ := hy
  icases genValRel_loc_source $$ Hrely with ⟨%lyt, %rfl, #Hbijy⟩
  have hunb := int_is_unboxed
  by_cases he : lys = lxs
  · subst lys
    ihave %heq := heapbij_loc_inj $$ Hbijx Hbijy
    subst lyt
    target_load
    target_load
    target_alloc lit as Hlit Hait
    target_alloc lrt as Hlrt Hart
    sim_pures
    let c := ((∅ : GMap Loc (Loc × NaLocsState)).insert lxs (lxt, naRead qx))
    let inv : IProp GF := iprop(∃ (z : Int) (vt vs : Val),
      lxt ↦t{qx} vxt ∗ lxs ↦s{qx} vxs ∗
      lis ↦s sv(#z) ∗ lit ↦t sv(#z) ∗ lrt ↦t vt ∗ lrs ↦s vs ∗
      val_rel vt vs ∗ naLocs π c ∗
      † lis …s 1 ∗ † lrs …s 1 ∗ † lit …t 1 ∗ † lrt …t 1)
    sim_bind (.while_ _ _) (.while_ _ _)
    to_sim
    iapply sim_while_while inv _ $$ [Hlis Hxt Hxs Hc Hlrs Hlit Hlrt Hais Hars Hait Hart] []
    · unfold inv c
      iexists (0 : Int), vxt, vxs
      iframe Hxt Hxs Hlis Hlit Hlrt Hlrs Hvx Hc Hais Hars Hait Hart
    unfold inv c
    iintro !> ⟨%z, %vrt, %vrs, Hxt, Hxs, Hlis, Hlit, Hlrt, Hlrs, #Hvr, Hc, Hais, Hars, Hait, Hart⟩
    source_load
    source_load
    target_load
    to_sim
    sim_pures
    by_cases hs : sv(#z) = vxs
    · subst vxs
      val_discr_source Hvx
      rw [decide_eq_true (show sv(#z) = sv(#z) from rfl)]
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      ileft
      rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
      iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
      sim_pures
      source_load
      target_load
      sim_pures
      source_free
      source_free
      target_free
      target_free
      sim_pures
      to_sim
      iapply sim_bij_release (naRead qx) π _ _ _
        ((∅ : GMap Loc (Loc × NaLocsState)).insert lxs (lxt, naRead qx))
        lxs lxt sv(#z) sv(#z) (by simp) $$ Hbijx Hc Hxt Hxs Hvx
      rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
      iintro Hc
      sim_val
      imodintro
      iframe Hc Hvr
    · rw [decide_eq_false hs]
      by_cases ht : sv(#z) = vxt
      · subst vxt
        val_discr_target Hvx
        rename_i hsame
        exact False.elim (hs hsame.symm)
      rw [decide_eq_false ht]
      sim_pures
      source_load
      source_store
      source_load
      source_load
      source_bind (.binOp _ _ _)
      discr_source
      rename_i zr zs
      val_discr_source Hvx
      val_discr_source Hvr
      source_pures
      source_store
      target_load
      target_store
      target_load
      target_store
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      iright
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      iexists (z + 1), sv(#(zr + zs)), sv(#(zr + zs))
      iframe Hxt Hxs Hlis Hlit Hlrt Hlrs Hc Hais Hars Hait Hart
      apply pure_intro
      rfl
  · -- Distinct locations require another reader for the loop bound.
    to_sim
    iapply sim_bij_exploit_load π lyt lys _ _ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert lxs (lxt, naRead qx))
      ?_ (by rw [lookup_insert_ne he]; simp) $$ Hbijy Hc
    · intro P σ
      safe_reach_fill (.while_ _ _)
      refine safe_reach_pure (Λ := simpLang) _ _ _ _ _ _ _ (hp := pure_while _ _) trivial ?_
      safe_reach_fill (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_loadNa1 σ _ P) ?_
      rintro ⟨l, v, n, he, hv⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
    iintro %qy %vyt %vys Hyt Hys #Hvy Hc
    target_load
    target_load
    target_alloc lit as Hlit Hait
    target_alloc lrt as Hlrt Hart
    sim_pures
    let c := ((∅ : GMap Loc (Loc × NaLocsState)).insert lxs (lxt, naRead qx)).insert lys (lyt, naRead qy)
    let inv : IProp GF := iprop(∃ (z : Int) (vt vs : Val),
      lxt ↦t{qx} vxt ∗ lxs ↦s{qx} vxs ∗
      lyt ↦t{qy} vyt ∗ lys ↦s{qy} vys ∗
      lis ↦s sv(#z) ∗ lit ↦t sv(#z) ∗ lrt ↦t vt ∗ lrs ↦s vs ∗
      val_rel vt vs ∗ naLocs π c ∗
      † lis …s 1 ∗ † lrs …s 1 ∗ † lit …t 1 ∗ † lrt …t 1)
    sim_bind (.while_ _ _) (.while_ _ _)
    to_sim
    iapply sim_while_while inv _ $$ [Hyt Hys Hlis Hxt Hxs Hc Hlrs Hlit Hlrt Hais Hars Hait Hart] []
    · unfold inv c
      iexists (0 : Int), vxt, vxs
      iframe Hxt Hxs Hyt Hys Hlis Hlit Hlrt Hlrs Hvx Hc Hais Hars Hait Hart
    unfold inv c
    iintro !> ⟨%z, %vrt, %vrs, Hxt, Hxs, Hyt, Hys, Hlis, Hlit, Hlrt, Hlrs, #Hvr, Hc, Hais, Hars, Hait, Hart⟩
    source_load
    source_load
    target_load
    to_sim
    sim_pures
    by_cases hs : sv(#z) = vys
    · subst vys
      val_discr_source Hvy
      rw [decide_eq_true (show sv(#z) = sv(#z) from rfl)]
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      ileft
      rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
      iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
      sim_pures
      source_load
      target_load
      sim_pures
      source_free
      source_free
      target_free
      target_free
      sim_pures
      to_sim
      iapply sim_bij_release (naRead qy) π _ _ _ c lys lyt sv(#z) sv(#z)
        (by unfold c; simp) $$ Hbijy Hc Hyt Hys Hvy
      unfold c
      rw [GMap.erase_insert, GMap.erase_eq_self (by rw [lookup_insert_ne he]; simp)]
      iintro Hc
      iapply sim_bij_release (naRead qx) π _ _ _
        ((∅ : GMap Loc (Loc × NaLocsState)).insert lxs (lxt, naRead qx))
        lxs lxt vxt vxs (by simp) $$ Hbijx Hc Hxt Hxs Hvx
      rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
      iintro Hc
      sim_val
      imodintro
      iframe Hc Hvr
    · rw [decide_eq_false hs]
      by_cases ht : sv(#z) = vyt
      · subst vyt
        val_discr_target Hvy
        rename_i hsame
        exact False.elim (hs hsame.symm)
      rw [decide_eq_false ht]
      sim_pures
      source_load
      source_store
      source_load
      source_load
      source_bind (.binOp _ _ _)
      discr_source
      rename_i zr zs
      val_discr_source Hvx
      val_discr_source Hvr
      source_pures
      source_store
      target_load
      target_store
      target_load
      target_store
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      iright
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      iexists (z + 1), sv(#(zr + zs)), sv(#(zr + zs))
      iframe Hxt Hxs Hyt Hys Hlis Hlit Hlrt Hlrs Hc Hais Hars Hait Hart
      apply pure_intro
      rfl


@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_s]
def hoist_load_s : Expr :=
  sl(let: r := ref #0 in
     let: i := ref #0 in
     while: !i ≠ !n do
       r <- !r + !i ;;
       i <- !i + #1
     od ;;
     let: res := !r in
     &(Free(sl(r))) ;; &(Free(sl(i))) ;; res)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_t]
def hoist_load_t : Expr :=
  sl(let: r := ref #0 in
     let: i := ref #0 in
     let: nval := !n in
     while: !i ≠ nval do
       r <- !r + !i ;;
       i <- !i + #1
     od ;;
     let: res := !r in
     &(Free(sl(r))) ;; &(Free(sl(i))) ;; res)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_sim]
theorem hoist_load_sim : ⊢ log_rel hoist_load_t hoist_load_s := by
  log_rel
  iintro %nt %ns #Hrel !> %π Hc
  source_alloc lrs as Hlrs Hars
  sim_pures
  source_alloc lis as Hlis Hais
  sim_pures
  target_alloc lrt as Hlrt Hart
  sim_pures
  target_alloc lit as Hlit Hait
  sim_pures
  by_cases hn : ∃ l, ns = Val.lit (.loc l)
  case neg =>
    source_while
    source_bind (.load _ _)
    discr_source
    exact False.elim (hn ⟨_, rfl⟩)
  obtain ⟨lₛ, rfl⟩ := hn
  icases genValRel_loc_source $$ Hrel with ⟨%lₜ, %rfl, #Hbij⟩
  to_sim
  iapply sim_bij_exploit_load π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hbij Hc
  · intro P σ
    safe_reach_fill (.while_ _ _)
    refine safe_reach_base_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.while_ _ _ _) ?_
    safe_reach_fill (.load _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_loadNa1 σ _ P) ?_
    rintro ⟨l, v, n, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
  iintro %q %vt %vs Ht Hs #Hv Hc
  ihave %hne₁ := heapPointsto_ne (sheapG_heapSource GF) lrs lₛ q _ _ $$ Hlrs Hs
  ihave %hne₂ := heapPointsto_ne (sheapG_heapSource GF) lis lₛ q _ _ $$ Hlis Hs
  have hunb := int_is_unboxed
  target_load
  sim_pures
  sim_bind (.while_ _ _) (.while_ _ _)
  let c := (∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naRead q)
  let inv : IProp GF := iprop(∃ zi zr : Int,
    † lrs …s 1 ∗ † lis …s 1 ∗ † lrt …t 1 ∗ † lit …t 1 ∗
    lrs ↦s sv(#zr) ∗ lis ↦s sv(#zi) ∗ lrt ↦t sv(#zr) ∗ lit ↦t sv(#zi) ∗
    lₜ ↦t{q} vt ∗ lₛ ↦s{q} vs ∗ naLocs π c)
  to_sim
  iapply sim_while_while inv _ $$ [Hars Hais Hart Hait Hlrs Hlis Hlrt Hlit Ht Hs Hc] []
  · unfold inv c
    iexists (0 : Int), (0 : Int)
    iframe
  unfold inv c
  iintro !> ⟨%zi, %zr, Hars, Hais, Hart, Hait, Hlrs, Hlis, Hlrt, Hlit, Ht, Hs, Hc⟩
  source_load
  source_load
  target_load
  sim_pures
  by_cases hs : sv(#zi) = vs
  · subst vs
    val_discr_source Hv
    rw [decide_eq_true (show sv(#zi) = sv(#zi) from rfl)]
    sim_pures
    iapply simExpr_base (Λ := simpLang)
    ileft
    rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
    iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
    sim_pures
    source_load
    target_load
    sim_pures
    source_free
    source_free
    target_free
    target_free
    sim_pures
    to_sim
    iapply sim_bij_release (naRead q) π _ _ _ c lₛ lₜ sv(#zi) sv(#zi)
      (by unfold c; simp) $$ Hbij Hc Ht Hs Hv
    unfold c
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hc
    sim_val
    imodintro
    iframe Hc
    apply pure_intro
    rfl
  · rw [decide_eq_false hs]
    by_cases ht : sv(#zi) = vt
    · subst vt
      val_discr_target Hv
      rename_i hsame
      exact False.elim (hs hsame.symm)
    rw [decide_eq_false ht]
    sim_pures
    source_load
    source_load
    source_store
    source_load
    source_store
    target_load
    target_load
    target_store
    target_load
    target_store
    sim_pures
    iapply simExpr_base (Λ := simpLang)
    iright
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    iexists (zi + 1), (zr + zi)
    iframe

open Iris.Std.LawfulSet BigSepS BigSepL

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_unknown_s]
def hoist_load_unknown_s (e : Expr) : Expr :=
  sl(let: r := ref #0 in
     let: i := ref #0 in
     while: &e do
       r <- !r + !m ;;
       i <- !i + #1
     od ;;
     &(Free(sl(i))) ;;
     let: res := !r in
     &(Free(sl(r))) ;; res)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_unknown_t]
def hoist_load_unknown_t (e : Expr) : Expr :=
  sl(let: i := ref #0 in
     if: &e then
       let: mval := !m in
       let: r := ref mval in
       i <- !i + #1 ;;
       while: &e do
         r <- !r + mval ;;
         i <- !i + #1
       od ;;
       &(Free(sl(i))) ;;
       let: res := !r in
       &(Free(sl(r))) ;; res
     else
       &(Free(sl(i))) ;; #0)

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_unknown_sim]
theorem hoist_load_unknown_sim (e : Expr)
    (he : freeVars e ⊆ Iris.Std.LawfulSet.ofList [Ident.ofString "n", Ident.ofString "i"])
    (hw : GenExprWf ReadonlyWf e) :
    ⊢ log_rel (hoist_load_unknown_t e) (hoist_load_unknown_s e) := by
  log_rel
  iintro %mt %ms #Hrel₁ %nt %ns #Hrel₂ !> %π Hc
  source_alloc lrs as Hlrs Hars
  sim_pures
  source_alloc lis as Hlis Hais
  sim_pures
  target_alloc lit as Hlit Hait
  sim_pures
  to_sim
  iapply sim_updateSI (Λ := simpLang)
  iapply sim_bij_freeable_ne_val lis mt ms _ (some 1) $$ Hrel₁ Hais
  iintro %hne₃ Hais
  iapply sim_updateSI (Λ := simpLang)
  iapply sim_bij_freeable_ne_val lrs mt ms _ (some 1) $$ Hrel₁ Hars
  iintro %hne₁ Hars
  iapply sim_bij_insert π lit lis sv(#0) sv(#0) _ _ _ $$ Hait Hais Hlit Hlis []
  · apply pure_intro
    rfl
  iintro #Hbiji
  source_while
  to_sim
  sim_bind (substMap _ _) (substMap _ _)
  to_sim
  let σt := ((∅ : GMap Ident Val).insert (Ident.ofString "n") nt).insert
    (Ident.ofString "i") sv(#lit)
  let σs := ((∅ : GMap Ident Val).insert (Ident.ofString "n") ns).insert
    (Ident.ofString "i") sv(#lis)
  have hdom : dom σt = dom σs := by simp only [σt, σs, dom_insert, dom_empty]
  have hfree : freeVars e ⊆ dom σt := by
    intro k hk
    have hm := mem_ofList.mpr (he k hk)
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl <;> simp [σt, dom_insert]
  ihave #Hzip : substMapRel (Λ := simpLang) val_rel (dom σt) (mapZip σt σs) $$ []
  · unfold substMapRel
    apply bigSepS_intro
    intro k hk
    simp only [σt, dom_insert, dom_empty, mem_union, mem_singleton, mem_empty,
      _root_.or_false] at hk
    iintro ⟨⟨-, #Hn⟩, #Hi⟩
    rw [lookup_mapZip]
    rcases hk with rfl | rfl
    · simp only [σt, σs, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, Option.map_some]
      rw [show val_rel sv(#lit) sv(#lis) = (lit ↔h lis : IProp GF) from rfl]
      iexact Hi
    · have hne : Ident.ofString "n" ≠ Ident.ofString "i" := by decide
      simp only [σt, σs, lookup_insert_ne hne, Std.ExtTreeMap.getElem?_insert_self,
        Option.bind_some, Option.map_some]
      iexact Hn
  iapply sim_refl locRel (readonlyThreadOwn [] ∅) ReadonlyWf π σt σs e _
    hdom hfree (readonly_logRel_structural [] ∅) hw $$ Hzip [Hc]
  · unfold readonlyThreadOwn pointstoList
    iframe Hc
    isplitr
    · ipureintro
      intro l t ns hl
      simp at hl
    iapply bigSepL_nil.mpr
    itrivial
  iintro %vₜ %vₛ
  unfold readonlyThreadOwn
  iintro ⟨-, Hc, -⟩ Hv
  rw [show Expr.val vₜ = Simuliris.ofVal (Λ := simpLang) vₜ from rfl,
    show Expr.val vₛ = Simuliris.ofVal (Λ := simpLang) vₛ from rfl]
  iapply liftPost_val (Λ := simpLang) _ vₜ vₛ
  source_bind (.ite _ _ _)
  discr_source
  val_discr_source Hv
  rename_i b _
  cases b <;> sim_pures <;> sim_pures
  · sim_bind (.freeN _ _) (.freeN _ _)
    to_sim
    iapply sim_bij_free π lit lis _ 1 ∅ (by simp) $$ Hbiji Hc
    iintro Hc
    sim_val
    source_load
    source_free
    sim_pures
    sim_val
    imodintro
    iframe Hc
    apply pure_intro
    rfl
  · source_bind (.load _ _)
    discr_source
    rename_i lₛ
    icases genValRel_loc_source $$ Hrel₁ with ⟨%lₜ, %rfl, #Hbij⟩
    iterate 3 iapply sourceRed_base (Λ := simpLang)
    iterate 3 imodintro
    to_sim
    iapply sim_bij_exploit_load π lₜ lₛ _ _ _ ∅ ?_ (by simp) $$ Hbij Hc
    · intro P σ
      safe_reach_fill (.load _ _)
      refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
        (hi := safe_implies_loadNa1 σ _ P) ?_
      rintro ⟨l, v, n, he, hv⟩
      simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
      subst l
      exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨rfl, n, v, hv⟩)
    iintro %q %vt %vs Ht Hs #Hm Hc
    ihave %hne₂ := heapPointsto_ne (sheapG_heapSource GF) lrs lₛ q _ _ $$ Hlrs Hs
    source_load
    sim_pures
    source_load
    sim_pures
    source_bind (.binOp .plus _ _)
    discr_source
    rename_i m
    icases genValRel_litint_source $$ Hm with %rfl
    sim_pures
    rw [Int.zero_add]
    source_store
    target_load
    target_alloc lrt as Hlrt Hart
    sim_pures
    to_sim
    iapply sim_bij_insert π lrt lrs sv(#m) sv(#m) _ _ _ $$ Hart Hars Hlrt Hlrs []
    · apply pure_intro
      rfl
    iintro #Hbijr
    let c := (∅ : GMap Loc (Loc × NaLocsState)).insert lₛ (lₜ, naRead q)
    have hni : c[lis]? = none := by
      have hne : lis ≠ lₛ := fun h => hne₃ (congrArg Loc.block h)
      unfold c
      rw [lookup_insert_ne hne]
      rfl
    have hnr : c[lrs]? = none := by
      unfold c
      rw [lookup_insert_ne hne₂]
      rfl
    sim_bind (.load _ _) (.load _ _)
    to_sim
    iapply sim_bij_load π lit lis _ c .na1 hni (by decide) $$ Hbiji Hc
    iintro %t₁ %s₁ Hv₁ Hc
    sim_val
    source_bind (.binOp .plus _ _)
    discr_source
    val_discr_source Hv₁
    sim_pures
    sim_pures
    sim_bind (.store _ _ _) (.store _ _ _)
    to_sim
    iapply sim_bij_store_na π lit lis _ _ _ c hni $$ Hbiji Hc []
    · apply pure_intro
      rfl
    iintro Hc
    sim_val
    sim_pures
    sim_bind (.while_ _ _) (.while_ _ _)
    to_sim
    let inv : IProp GF := iprop(lₜ ↦t{q} sv(#m) ∗ lₛ ↦s{q} sv(#m) ∗ naLocs π c)
    iapply sim_while_while inv _ $$ [Ht Hs Hc] []
    · unfold inv c
      iframe
    unfold inv
    iintro !> ⟨Ht, Hs, Hc⟩
    sim_bind (substMap _ _) (substMap _ _)
    to_sim
    let cells := [((((lₜ, lₛ), sv(#m)), sv(#m)), q)]
    iapply sim_refl locRel (readonlyThreadOwn cells c) ReadonlyWf π σt σs e _
      hdom hfree (readonly_logRel_structural cells c) hw $$ Hzip [Hc Ht Hs]
    · unfold readonlyThreadOwn pointstoList cells
      iframe Hc
      isplitr
      · ipureintro
        intro l t st hl
        by_cases h : l = lₛ
        · subst l
          simp only [c, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨0, sv(#m), sv(#m), rfl⟩
        · simp [c, lookup_insert_ne h] at hl
      iapply bigSepL_singleton.mpr
      dsimp only
      iframe Ht Hs Hbij
      apply pure_intro
      rfl
    iintro %u %v
    unfold readonlyThreadOwn pointstoList cells
    iintro ⟨-, Hc, Hms⟩ Hb
    rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
      show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
    iapply liftPost_val (Λ := simpLang) _ u v
    icases bigSepL_singleton.mp $$ Hms with ⟨Ht, Hs, -, -⟩
    discr_source
    val_discr_source Hb
    rename_i b _
    cases b <;> sim_pures
    case true =>
      source_load
      sim_pures
      sim_bind (.load _ _) (.load _ _)
      to_sim
      iapply sim_bij_load_na π lrt lrs _ c hnr $$ Hbijr Hc
      iintro %tᵣ %sᵣ Hvᵣ Hc
      sim_val
      source_bind (.binOp .plus _ _)
      discr_source
      val_discr_source Hvᵣ
      sim_pures
      sim_pures
      sim_bind (.store _ _ _) (.store _ _ _)
      to_sim
      iapply sim_bij_store_na π lrt lrs _ _ _ c hnr $$ Hbijr Hc []
      · apply pure_intro
        rfl
      iintro Hc
      sim_val
      sim_pures
      sim_bind (.load _ _) (.load _ _)
      to_sim
      iapply sim_bij_load_na π lit lis _ c hni $$ Hbiji Hc
      iintro %tᵢ %sᵢ Hvᵢ Hc
      sim_val
      source_bind (.binOp .plus _ _)
      discr_source
      val_discr_source Hvᵢ
      sim_pures
      sim_pures
      sim_bind (.store _ _ _) (.store _ _ _)
      to_sim
      iapply sim_bij_store_na π lit lis _ _ _ c hni $$ Hbiji Hc []
      · apply pure_intro
        rfl
      iintro Hc
      sim_val
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      iright
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      iframe Ht Hs Hc
    case false =>
      iapply simExpr_base (Λ := simpLang)
      ileft
      rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
      iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
      sim_pures
      sim_bind (.freeN _ _) (.freeN _ _)
      to_sim
      iapply sim_bij_free π lit lis _ 1 c (by
        rintro j ⟨_, _⟩
        rw [show j = 0 by omega, locAdd_zero]
        exact hni) $$ Hbiji Hc
      iintro Hc
      sim_val
      sim_pures
      sim_bind (.load _ _) (.load _ _)
      to_sim
      iapply sim_bij_load_na π lrt lrs _ c hnr $$ Hbijr Hc
      iintro %tr %sr Hvr Hc
      sim_val
      sim_pures
      sim_bind (.freeN _ _) (.freeN _ _)
      to_sim
      iapply sim_bij_free π lrt lrs _ 1 c (by
        rintro j ⟨_, _⟩
        rw [show j = 0 by omega, locAdd_zero]
        exact hnr) $$ Hbijr Hc
      iintro Hc
      iapply sim_bij_release (naRead q) π _ _ _ c lₛ lₜ sv(#m) sv(#m)
        (by unfold c; simp) $$ Hbij Hc Ht Hs []
      · apply pure_intro
        rfl
      unfold c
      rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
      iintro Hc
      sim_val
      sim_pures
      sim_val
      imodintro
      iframe Hc Hvr

end DataRace

section Closed
@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_ctx]
theorem hoist_load_ctx : CtxRef hoist_load_t hoist_load_s := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact hoist_load_sim

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_both_ctx]
theorem hoist_load_both_ctx : CtxRef hoist_load_both_t hoist_load_both_s := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact hoist_load_both_sim

@[rocq_alias simuliris.simulang.na_inv.examples.data_races.hoist_load_unknown_ctx]
theorem hoist_load_unknown_ctx (e : Expr)
    (he : freeVars e ⊆ Iris.Std.LawfulSet.ofList [Ident.ofString "n", Ident.ofString "i"])
    (hw : GenExprWf ReadonlyWf e) :
    CtxRef (hoist_load_unknown_t e) (hoist_load_unknown_s e) := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact hoist_load_unknown_sim e he hw

end Closed
end Simuliris.SimuLang.NaInv.Examples.DataRaces
