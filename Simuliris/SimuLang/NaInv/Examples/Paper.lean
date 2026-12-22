/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/examples/paper.v at 669e5f6.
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
public import Simuliris.SimuLang.Hoare
public import Simuliris.SimuLang.NaInv.Inv
public import Simuliris.SimuLang.NaInv.ReadonlyRefl
public import Simuliris.SimuLang.NaInv.Adequacy

/-! Data race examples from the Simuliris paper. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv.Examples.Paper
open SimpLang Iris Iris.BI NaLocsState GMap

section DataRace
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_sc_unopt]
def load_na_sc_unopt : Expr := sl(x <- #42 ;; !ˢᶜy ;; !x)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_sc_opt]
def load_na_sc_opt : Expr := sl(x <- #42 ;; !ˢᶜy ;; #42)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_sc_sim]
theorem load_na_sc_sim (π : ThreadId) (xₜ xₛ yₛ yₜ : Loc) :
    ⊢ {{{ xₜ ↔h xₛ ∗ yₜ ↔h yₛ ∗ naLocs π ∅ }}}
        (subst (Ident.ofString "x") sv(#xₜ) (subst (Ident.ofString "y") sv(#yₜ) load_na_sc_opt)) ⪯[π]
        (subst (Ident.ofString "x") sv(#xₛ) (subst (Ident.ofString "y") sv(#yₛ) load_na_sc_unopt))
      {{{ liftPost (Λ := simpLang) (fun v w => iprop(⌜v = w⌝ ∗ naLocs π ∅)) }}} := by
  unfold hoareSim load_na_sc_opt load_na_sc_unopt
  iintro !> ⟨#Hx, #Hy, Hcol⟩
  simpl_subst
  iapply sim_bij_exploit_store π xₜ xₛ _ _ _ ∅ ?_ (by simp) $$ Hx Hcol
  · intro P σ
    safe_reach_fill (.store _ _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, v, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨sv(#42), rfl, v, hv⟩)
  iintro %vₜ %vₛ Hxt Hxs Hv Hcol
  source_store
  target_store
  sim_pures
  by_cases he : yₛ = xₛ
  · subst yₛ
    ihave %heq := heapbij_loc_inj $$ Hx Hy
    subst yₜ
    source_load
    target_load
    sim_pures
    source_load
    to_sim
    iapply sim_bij_release naExcl π _ _ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      xₛ xₜ sv(#42) sv(#42) (by simp) $$ Hx Hcol Hxt Hxs []
    · apply pure_intro
      rfl
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hcol
    sim_val
    imodintro
    iframe Hcol
    ipureintro
    rfl
  · sim_bind (.load _ _) (.load _ _)
    to_sim
    iapply sim_bij_load_sc π yₜ yₛ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      (by rw [lookup_insert_ne he]; simp) $$ Hy Hcol
    iintro %u %v _ Hcol
    sim_val
    sim_pures
    source_load
    to_sim
    iapply sim_bij_release naExcl π _ _ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      xₛ xₜ sv(#42) sv(#42) (by simp) $$ Hx Hcol Hxt Hxs []
    · apply pure_intro
      rfl
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hcol
    sim_val
    imodintro
    iframe Hcol
    ipureintro
    rfl

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_sc_log]
theorem load_na_sc_log : ⊢ log_rel load_na_sc_opt load_na_sc_unopt := by
  log_rel
  iintro %xt %xs #Hx' %yt %ys #Hy' !> %π Hcol
  sim_bind (.store _ _ _) (.store _ _ _)
  discr_source
  rename_i xₛ
  icases genValRel_loc_source $$ Hx' with ⟨%xₜ, %rfl, #Hx⟩
  to_sim
  iapply sim_bij_exploit_store π xₜ xₛ _ _ _ ∅ ?_ (by simp) $$ Hx Hcol
  · intro P σ
    safe_reach_fill (.store _ _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, v, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨sv(#42), rfl, v, hv⟩)
  iintro %vₜ %vₛ Hxt Hxs Hv Hcol
  source_store
  target_store
  sim_val
  sim_pures
  sim_bind (.load _ _) (.load _ _)
  discr_source
  rename_i yₛ
  icases genValRel_loc_source $$ Hy' with ⟨%yₜ, %rfl, #Hy⟩
  by_cases he : yₛ = xₛ
  · subst yₛ
    ihave %heq := heapbij_loc_inj $$ Hx Hy
    subst yₜ
    source_load
    target_load
    sim_val
    sim_pures
    source_load
    to_sim
    iapply sim_bij_release naExcl π _ _ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      xₛ xₜ sv(#42) sv(#42) (by simp) $$ Hx Hcol Hxt Hxs []
    · apply pure_intro
      rfl
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hcol
    sim_val
    imodintro
    iframe Hcol
    apply pure_intro
    rfl
  · sim_bind (.load _ _) (.load _ _)
    to_sim
    iapply sim_bij_load_sc π yₜ yₛ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      (by rw [lookup_insert_ne he]; simp) $$ Hy Hcol
    iintro %u %v _ Hcol
    sim_val
    sim_pures
    source_load
    to_sim
    iapply sim_bij_release naExcl π _ _ _
      ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
      xₛ xₜ sv(#42) sv(#42) (by simp) $$ Hx Hcol Hxt Hxs []
    · apply pure_intro
      rfl
    rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
    iintro Hcol
    sim_val
    imodintro
    iframe Hcol
    apply pure_intro
    rfl

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_unopt]
def load_na_unopt (e : Expr) : Expr := sl(x <- #42 ;; &e ;; !x)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_opt]
def load_na_opt (e : Expr) : Expr := sl(x <- #42 ;; &e ;; #42)

open Iris.Std.LawfulSet BigSepL

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_log]
theorem load_na_log (e : Expr) (hw : GenExprWf ReadonlyWf e) :
    ⊢ log_rel (load_na_opt e) (load_na_unopt e) := by
  unfold genLogRel load_na_opt load_na_unopt
  iintro !> %π %m #Hsubst Hcol
  dsimp only [Language.substMap, Language.freeVars, freeVars, substMap,
    freeVars.binderToCtx, binderDelete]
  icases substMapRel_lookup (Λ := simpLang) _ (Ident.ofString "x") ?_ $$ Hsubst with
    ⟨%xt, %xs, %heq, #Hx'⟩
  · simp only [mem_union, mem_singleton, _root_.true_or]
  simp only [lookup_fmap, heq, Option.map_some]
  sim_bind (.store _ _ _) (.store _ _ _)
  discr_source
  rename_i xₛ
  icases genValRel_loc_source $$ Hx' with ⟨%xₜ, %rfl, #Hx⟩
  to_sim
  iapply sim_bij_exploit_store π xₜ xₛ _ _ _ ∅ ?_ (by simp) $$ Hx Hcol
  · intro P σ
    safe_reach_fill (.store _ _ _)
    refine safe_reach_safe_implies (Λ := simpLang) _ σ _ P _
      (hi := safe_implies_storeNa1 σ _ P _) ?_
    rintro ⟨l, v, he, hv⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l
    exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨sv(#42), rfl, v, hv⟩)
  iintro %vₜ %vₛ Hxt Hxs Hv Hcol
  source_store
  target_store
  sim_val
  sim_pures
  sim_bind (substMap _ _) (substMap _ _)
  ihave #Hsubst' := substMapRel_weaken (Λ := simpLang) _ _ (freeVars e) m ?_ $$ Hsubst
  · intro k hk
    simp only [mem_union, mem_diff, mem_empty, hk, not_false_eq_true, _root_.and_true,
      _root_.true_or, _root_.or_true]
  ihave %hdom := substMapRel_dom (Λ := simpLang) _ _ _ $$ Hsubst'
  to_sim
  let ms : List ((((Loc × Loc) × Val) × Val) × Qp) := [((((xₜ, xₛ), sv(#42)), sv(#42)), 1)]
  let c := (∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl)
  iapply sim_refl' locRel (readonlyThreadOwn ms c) ReadonlyWf π (fmap Prod.fst m) (fmap Prod.snd m) e _
    (by rw [dom_fmap, dom_fmap]) (by rwa [dom_fmap]) (readonly_logRel_structural ms c) hw
    $$ [] [Hcol Hxt Hxs]
  · rw [mapZip_fst_snd]
    iexact Hsubst'
  · unfold readonlyThreadOwn pointstoList ms c
    iframe Hcol
    isplitr
    · ipureintro
      intro l t ns hl
      by_cases he : l = xₛ
      · subst l
        simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨0, sv(#42), sv(#42), rfl⟩
      · rw [lookup_insert_ne he] at hl
        simp at hl
    iapply bigSepL_singleton.mpr
    dsimp only
    iframe Hxt Hxs Hx
    apply pure_intro
    rfl
  iintro %u %v
  unfold readonlyThreadOwn pointstoList ms c
  iintro ⟨-, Hcol, Hms⟩ -
  icases bigSepL_singleton.mp $$ Hms with ⟨Hxt, Hxs, -, -⟩
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v

  sim_pures
  source_load
  to_sim
  iapply sim_bij_release naExcl π _ _ _
    ((∅ : GMap Loc (Loc × NaLocsState)).insert xₛ (xₜ, naExcl))
    xₛ xₜ sv(#42) sv(#42) (by simp) $$ Hx Hcol Hxt Hxs []
  · apply pure_intro
    rfl
  rw [GMap.erase_insert, GMap.erase_eq_self (by simp)]
  iintro Hcol
  sim_val
  imodintro
  iframe Hcol
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.na_inv.examples.paper.hoist_load_both_unopt]
def hoist_load_both_unopt : Expr :=
  sl(let: i := ref #0 in
     let: r := ref (!y) in
     while: !i ≠ !x do
       i <- !i + #1 ;;
       r <- !r + !y
     od ;;
     !r)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.hoist_load_both_opt]
def hoist_load_both_opt : Expr :=
  sl(let: n := !x in
     let: m := !y in
     let: i := ref #0 in
     let: r := ref m in
     while: !i ≠ n do
       i <- !i + #1 ;;
       r <- !r + m
     od ;;
     !r)

@[rocq_alias simuliris.simulang.na_inv.examples.paper.int_is_unboxed]
theorem int_is_unboxed (z : Int) : ValIsUnboxed sv(#z) := trivial

@[rocq_alias simuliris.simulang.na_inv.examples.paper.hoist_load_both_log]
theorem hoist_load_both_log : ⊢ log_rel hoist_load_both_opt hoist_load_both_unopt := by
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
      val_rel vt vs ∗ naLocs π c)
    sim_bind (.while_ _ _) (.while_ _ _)
    to_sim
    iapply sim_while_while inv _ $$ [Hlis Hxt Hxs Hc Hlrs Hlit Hlrt] []
    · unfold inv c
      iexists (0 : Int), vxt, vxs
      iframe Hxt Hxs Hlis Hlit Hlrt Hlrs Hvx Hc
    unfold inv c
    iintro !> ⟨%z, %vrt, %vrs, Hxt, Hxs, Hlis, Hlit, Hlrt, Hlrs, #Hvr, Hc⟩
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
      iframe Hxt Hxs Hlis Hlit Hlrt Hlrs Hc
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
      val_rel vt vs ∗ naLocs π c)
    sim_bind (.while_ _ _) (.while_ _ _)
    to_sim
    iapply sim_while_while inv _ $$ [Hyt Hys Hlis Hxt Hxs Hc Hlrs Hlit Hlrt] []
    · unfold inv c
      iexists (0 : Int), vxt, vxs
      iframe Hxt Hxs Hyt Hys Hlis Hlit Hlrt Hlrs Hvx Hc
    unfold inv c
    iintro !> ⟨%z, %vrt, %vrs, Hxt, Hxs, Hyt, Hys, Hlis, Hlit, Hlrt, Hlrs, #Hvr, Hc⟩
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
      iframe Hxt Hxs Hyt Hys Hlis Hlit Hlrt Hlrs Hc
      apply pure_intro
      rfl

end DataRace

section Closed

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_sc_ctx]
theorem load_na_sc_ctx : CtxRef load_na_sc_opt load_na_sc_unopt := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact load_na_sc_log

@[rocq_alias simuliris.simulang.na_inv.examples.paper.load_na_ctx]
theorem load_na_ctx (e : Expr) (hw : GenExprWf ReadonlyWf e) :
    CtxRef (load_na_opt e) (load_na_unopt e) := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact load_na_log e hw

@[rocq_alias simuliris.simulang.na_inv.examples.paper.hoist_load_both_ctx]
theorem hoist_load_both_ctx : CtxRef hoist_load_both_opt hoist_load_both_unopt := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  exact hoist_load_both_log

end Closed
end Simuliris.SimuLang.NaInv.Examples.Paper
