/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/gen_refl.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.GenValRel
public import Simuliris.SimuLang.Wf

/-! Logical relation rules using the structure of the generic value relation. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang GMap Iris Iris.BI Iris.Std.LawfulSet
local stepindex Nat
local bi (IProp GF)

section LogRel
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
variable (R : Loc → Loc → IProp GF) [hpers : ∀ t s, Persistent (R t s)] (threadOwn : ThreadId → IProp GF)
local notation "vrel" => genValRel R
local notation "lrel" => genLogRel (Λ := simpLang) vrel threadOwn
local notation "extR" => extRel (Λ := simpLang) (PROP := IProp GF)
local notation "simV" => sim (Λ := simpLang)
local notation "simE" => simExpr (Λ := simpLang)

omit hpers in
@[rocq_alias simuliris.simulang.gen_refl.gen_log_rel_func]
theorem genLogRel_func (x : Ident) (eₜ eₛ : Expr)
    (hext : ∀ t s π, extR π t s ⊣⊢ threadOwn π ∗ vrel t s)
    (hvars : freeVars eₜ ∪ freeVars eₛ ⊆ {x}) :
    ⊢ lrel eₜ eₛ -∗ funcRel (Λ := simpLang) (x, eₜ) (x, eₛ) := by
  unfold funcRel
  iintro Hlog %t %s %π Hext
  icases (hext t s π).mp $$ Hext with ⟨Ht, Hv⟩
  iapply sim_wand (Λ := simpLang) _ _ (fun t s => iprop(threadOwn π ∗ vrel t s))
    $$ [Hlog Hv Ht]
  · dsimp only [simpLang, SimpLang.applyFunc]
    rw [← substMap_singleton, ← substMap_singleton]
    iapply genLogRel_singleton (Λ := simpLang) vrel threadOwn eₜ eₛ t s x π hvars $$ Hlog Hv Ht
  iintro %u %v H
  iapply (hext u v π).mpr $$ H

omit [SHeapGS GF] [SHeapInv GF] hpers in
@[rocq_alias simuliris.simulang.gen_refl.val_wf_sound]
theorem valWf_sound (v : Val) (hw : ValWf v) : ⊢ vrel v v := by
  induction v with
  | lit l =>
    cases l <;> first | contradiction | (rw [genValRel.eq_def]; ipureintro; rfl)
  | pair v₁ v₂ ih₁ ih₂ =>
    rw [ValWf] at hw
    rw [genValRel.eq_def]
    isplitl
    · iapply ih₁ hw.1
    · iapply ih₂ hw.2
  | injL v ih | injR v ih =>
    rw [genValRel.eq_def]
    exact ih hw

@[rocq_alias simuliris.simulang.gen_refl.call_not_val]
private theorem call_not_val (v₁ v₂ : Expr) :
    Simuliris.toVal (Λ := simpLang) (.call v₁ v₂) = none := by
  unfold Simuliris.toVal
  dsimp only [simpLang, toClass]
  rw [SimpLang.toVal.eq_def, SimpLang.toCall]
  cases toFName v₁ <;> cases SimpLang.toVal v₂ <;> rfl

omit [SHeapGS GF] [SHeapInv GF] hpers in
@[rocq_alias simuliris.simulang.gen_refl.gen_val_rel_val_is_unboxed]
theorem genValRel_valIsUnboxed (vₜ vₛ : Val) :
    ⊢ vrel vₜ vₛ -∗ ⌜ValIsUnboxed vₜ ↔ ValIsUnboxed vₛ⌝ := by
  iintro Hv
  cases vₛ with
  | lit l => cases l <;> val_discr_source Hv <;> ipureintro <;> rfl
  | pair v w =>
    icases genValRel_pair_source $$ Hv with ⟨%_, %_, %rfl, _, _⟩
    ipureintro
    rfl
  | injL v | injR v =>
    first
    | icases genValRel_injL_source $$ Hv with ⟨%_, %rfl, Hv⟩
    | icases genValRel_injR_source $$ Hv with ⟨%_, %rfl, Hv⟩
    cases v with
    | lit l => cases l <;> val_discr_source Hv <;> ipureintro <;> rfl
    | pair v w =>
      icases genValRel_pair_source $$ Hv with ⟨%_, %_, %rfl, _, _⟩
      ipureintro
      rfl
    | injL v =>
      icases genValRel_injL_source $$ Hv with ⟨%_, %rfl, _⟩
      ipureintro
      rfl
    | injR v =>
      icases genValRel_injR_source $$ Hv with ⟨%_, %rfl, _⟩
      ipureintro
      rfl

open Iris.ProofMode in
local macro (name := smartSimBind) "smart_sim_bind " t:term:max s:term:max h:pmTerm : tactic =>
  `(tactic| (
    sim_bind $t $s
    iapply sim_wand $$ ($h:pmTerm)))

attribute [rocq_alias simuliris.simulang.gen_refl.smart_sim_bind] smartSimBind

omit hpers in
@[rocq_alias simuliris.simulang.gen_refl.log_rel_var]
theorem logRel_var (x : Ident) : ⊢ lrel (.var x) (.var x) := by
  unfold genLogRel
  iintro !> %π %xs Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  icases substMapRel_lookup (Λ := simpLang) _ x ?_ $$ Hs with ⟨%t, %s, %h, Hv⟩
  · simp only [mem_union, mem_singleton, or_self]
  simp only [lookup_fmap, h, Option.map_some]
  sim_val
  imodintro
  iframe Ht Hv

@[rocq_alias simuliris.simulang.gen_refl.log_rel_let]
theorem logRel_let (x : Binder) (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.let_ x t₁ t₂) (.let_ x s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %t %s ⟨Ht, #Hv⟩
  sim_pures
  rw [subst'_substMap, subst'_substMap, ← binderInsert_fmap Prod.fst (t, s),
    ← binderInsert_fmap Prod.snd (t, s)]
  iapply IH₂ $$ %π %(binderInsert x (t, s) xs) [] Ht
  iapply substMapRel_insert (Λ := simpLang) _ _ x t s xs $$ [] Hv
  iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
  intro k hk
  cases x <;> simp only [binderDeleteGSet, freeVars.binderToCtx, mem_union,
    mem_diff, mem_singleton, mem_empty] at hk ⊢ <;> grind only

@[rocq_alias simuliris.simulang.gen_refl.log_rel_call]
theorem logRel_call (t₁ s₁ t₂ s₂ : Expr)
    (hext : ∀ π t s, extR π t s ⊣⊢ threadOwn π ∗ vrel t s) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.call t₁ t₂) (.call s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, #Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, #Hv₁⟩
  discr_source
  val_discr_source Hv₁
  iapply sim_call π _ _ v₂ w₂ _ _ rfl rfl $$ [Ht]
  · iapply (hext π v₂ w₂).mpr
    iframe Ht Hv₂
  iintro %t %s H
  rw [show Expr.val t = Simuliris.ofVal (Λ := simpLang) t from rfl,
    show Expr.val s = Simuliris.ofVal (Λ := simpLang) s from rfl]
  iapply liftPost_val (Λ := simpLang) _ t s
  iapply (hext π t s).mp $$ H

omit hpers in
@[rocq_alias simuliris.simulang.gen_refl.log_rel_unop]
theorem logRel_unOp (t s : Expr) (o : UnOp) :
    ⊢ lrel t s -∗ lrel (.unOp o t) (.unOp o s) := by
  unfold genLogRel
  iintro #IH !> %π %xs Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [Hs] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  cases o <;> sim_pures <;> discr_source <;> val_discr_source Hv <;> sim_pures <;> sim_val
  all_goals
    imodintro
    iframe Ht
    apply pure_intro
    rfl

@[rocq_alias simuliris.simulang.gen_refl.log_rel_binop]
theorem logRel_binOp (t₁ s₁ t₂ s₂ : Expr) (o : BinOp)
    (hf : LocRelFuncLaw R) (hi : LocRelInjLaw R) (hshift : LocRelOffsetLaw R) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.binOp o t₁ t₂) (.binOp o s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, Hv₁⟩
  cases o <;> sim_pures <;> discr_source
  all_goals try val_discr_source Hv₁
  all_goals try val_discr_source Hv₂
  all_goals sim_pures
  all_goals try (sim_val; imodintro; iframe Ht; apply pure_intro; rfl)
  · source_binop
    · simp [binOpEval, binOpEvalInt, *]
      rfl
    target_binop
    · simp [binOpEval, binOpEvalInt, *]
      rfl
    sim_val
    imodintro
    iframe Ht
    apply pure_intro
    rfl
  · source_binop
    · simp [binOpEval, binOpEvalInt, *]
      rfl
    target_binop
    · simp [binOpEval, binOpEvalInt, *]
      rfl
    sim_val
    imodintro
    iframe Ht
    apply pure_intro
    rfl
  · ihave %h₁ := genValRel_valIsUnboxed $$ Hv₁
    ihave %h₂ := genValRel_valIsUnboxed $$ Hv₂
    have ht : ValsCompareSafe v₁ v₂ := by
      rw [ValsCompareSafe, h₁, h₂]
      assumption
    sim_pures
    sim_val
    imodintro
    iframe Ht
    by_cases he : v₁ = v₂
    · subst v₂
      ihave %hs := genValRel_func R _ _ _ hf $$ Hv₁ Hv₂
      subst w₂
      apply pure_intro
      simp
    by_cases hs : w₁ = w₂
    · subst w₂
      ihave %h := genValRel_inj R _ _ _ hi $$ Hv₁ Hv₂
      contradiction
    apply pure_intro
    simp [he, hs]
  · sim_val
    imodintro
    iframe Ht
    rw [genValRel.eq_def R (.lit (.loc _)) (.lit (.loc _))]
    iapply hshift _ _ _ $$ Hv₁

@[rocq_alias simuliris.simulang.gen_refl.log_rel_if]
theorem logRel_if (t₁ s₁ t₂ s₂ t₃ s₃ : Expr) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel t₃ s₃ -∗
      lrel (.ite t₁ t₂ t₃) (.ite s₁ s₂ s₃) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ #IH₃ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v %w ⟨Ht, Hv⟩
  discr_source
  val_discr_source Hv
  rename_i b _
  cases b <;> sim_pures
  all_goals
    first | iapply IH₂ $$ %π %xs [] Ht | iapply IH₃ $$ %π %xs [] Ht
    iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only

@[rocq_alias simuliris.simulang.gen_refl.log_rel_while]
theorem logRel_while (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.while_ t₁ t₂) (.while_ s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  to_sim
  iapply sim_while_while (threadOwn π) $$ Ht
  iintro !> Ht
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v %w ⟨Ht, Hv⟩
  discr_source
  val_discr_source Hv
  rename_i b _
  cases b <;> sim_pures
  · iapply simExpr_base
    ileft
    unfold liftPost
    iexists sv(#()), sv(#())
    dsimp only
    iframe Ht
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    apply pure_intro
    rfl
  · smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
    · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
      intro k hk
      simp only [mem_union] at hk ⊢
      grind only
    iintro %_ %_ ⟨Ht, _⟩
    sim_pures
    iapply simExpr_base
    iright
    iframe Ht
    isplitr <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulang.gen_refl.log_rel_pair]
theorem logRel_pair (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.pair t₁ t₂) (.pair s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, Hv₁⟩
  sim_pures
  sim_val
  imodintro
  iframe Ht
  rw [genValRel.eq_def R (.pair _ _) (.pair _ _)]
  dsimp only
  iframe Hv₁ Hv₂

omit hpers in
@[rocq_alias simuliris.simulang.gen_refl.log_rel_fst]
theorem logRel_fst (t s : Expr) : ⊢ lrel t s -∗ lrel (.fst t) (.fst s) := by
  unfold genLogRel
  iintro #IH !> %π %xs Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [Hs] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  discr_source
  icases genValRel_pair_source $$ Hv with ⟨%_, %_, %rfl, Hv₁, Hv₂⟩
  sim_pures
  sim_val
  imodintro
  iframe Ht Hv₁

omit hpers in
@[rocq_alias simuliris.simulang.gen_refl.log_rel_snd]
theorem logRel_snd (t s : Expr) : ⊢ lrel t s -∗ lrel (.snd t) (.snd s) := by
  unfold genLogRel
  iintro #IH !> %π %xs Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [Hs] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  discr_source
  icases genValRel_pair_source $$ Hv with ⟨%_, %_, %rfl, Hv₁, Hv₂⟩
  sim_pures
  sim_val
  imodintro
  iframe Ht Hv₂

@[rocq_alias simuliris.simulang.gen_refl.log_rel_injl]
theorem logRel_injL (t s : Expr) : ⊢ lrel t s -∗ lrel (.injL t) (.injL s) := by
  unfold genLogRel
  iintro #IH !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  sim_pures
  sim_val
  imodintro
  iframe Ht
  rw [genValRel.eq_def R (.injL _) (.injL _)]
  iexact Hv

@[rocq_alias simuliris.simulang.gen_refl.log_rel_injr]
theorem logRel_injR (t s : Expr) : ⊢ lrel t s -∗ lrel (.injR t) (.injR s) := by
  unfold genLogRel
  iintro #IH !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  sim_pures
  sim_val
  imodintro
  iframe Ht
  rw [genValRel.eq_def R (.injR _) (.injR _)]
  iexact Hv

@[rocq_alias simuliris.simulang.gen_refl.log_rel_match]
theorem logRel_match (t s t₁ s₁ t₂ s₂ : Expr) (x₁ x₂ : Binder) :
    ⊢ lrel t s -∗ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗
      lrel (.match_ t x₁ t₁ x₂ t₂) (.match_ s x₁ s₁ x₂ s₂) := by
  unfold genLogRel
  iintro #IH #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v %w ⟨Ht, #Hv⟩
  discr_source
  · rename_i w'
    icases genValRel_injL_source $$ Hv with ⟨%v', %rfl, Hv'⟩
    sim_pures
    rw [subst'_substMap, subst'_substMap, ← binderInsert_fmap Prod.fst (v', w'),
      ← binderInsert_fmap Prod.snd (v', w')]
    iapply IH₁ $$ %π %(binderInsert x₁ (v', w') xs) [] Ht
    iapply substMapRel_insert (Λ := simpLang) _ _ x₁ v' w' xs $$ [] Hv'
    iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    cases x₁ <;> simp only [binderDeleteGSet, freeVars.binderToCtx, mem_union,
      mem_diff, mem_singleton, mem_empty] at hk ⊢ <;> grind only
  · rename_i w'
    icases genValRel_injR_source $$ Hv with ⟨%v', %rfl, Hv'⟩
    sim_pures
    rw [subst'_substMap, subst'_substMap, ← binderInsert_fmap Prod.fst (v', w'),
      ← binderInsert_fmap Prod.snd (v', w')]
    iapply IH₂ $$ %π %(binderInsert x₂ (v', w') xs) [] Ht
    iapply substMapRel_insert (Λ := simpLang) _ _ x₂ v' w' xs $$ [] Hv'
    iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    cases x₂ <;> simp only [binderDeleteGSet, freeVars.binderToCtx, mem_union,
      mem_diff, mem_singleton, mem_empty] at hk ⊢ <;> grind only

@[rocq_alias simuliris.simulang.gen_refl.log_rel_fork]
theorem logRel_fork (t s : Expr)
    (hfork : ∀ (eₛ eₜ : Expr) π Ψ, ⊢ threadOwn π -∗
      (threadOwn π -∗ simE Ψ π sl(#()) sl(#())) -∗
      (∀ π', threadOwn π' -∗
        simV (fun v w => iprop(threadOwn π' ∗ vrel v w)) π' eₜ eₛ) -∗
      simE Ψ π (.fork eₜ) (.fork eₛ)) :
    ⊢ lrel t s -∗ lrel (.fork t) (.fork s) := by
  unfold genLogRel
  iintro #IH !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  to_sim
  iapply hfork _ _ _ _ $$ Ht
  · iintro Ht
    sim_pures
    sim_val
    imodintro
    iframe Ht
    apply pure_intro
    rfl
  iintro %π' Ht
  iapply sim_wand $$ (IH $$ %π' %xs Hs Ht)
  iintro %v %w H
  iexact H

@[rocq_alias simuliris.simulang.gen_refl.log_rel_allocN]
theorem logRel_allocN (t₁ s₁ t₂ s₂ : Expr)
    (halloc : ∀ (n : Int) (v w : Val) π Ψ, 0 < n →
      ⊢ threadOwn π -∗ vrel v w -∗
        (∀ (lₜ lₛ : Loc), threadOwn π -∗ R lₜ lₛ -∗ simE Ψ π sl(#lₜ) sl(#lₛ)) -∗
        simE Ψ π (.allocN sl(#n) (.val v)) (.allocN sl(#n) (.val w))) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.allocN t₁ t₂) (.allocN s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, Hv₁⟩
  discr_source
  val_discr_source Hv₁
  iapply halloc _ _ _ _ _ ?_ $$ Ht Hv₂
  · assumption
  iintro %lₜ %lₛ Ht Hl
  sim_val
  imodintro
  iframe Ht
  rw [genValRel.eq_def R (.lit (.loc _)) (.lit (.loc _))]
  iexact Hl

@[rocq_alias simuliris.simulang.gen_refl.log_rel_freeN]
theorem logRel_freeN (t₁ s₁ t₂ s₂ : Expr)
    (hfree : ∀ (n : Int) (lₜ lₛ : Loc) π Ψ, 0 < n →
      ⊢ threadOwn π -∗ R lₜ lₛ -∗
        (threadOwn π -∗ simE Ψ π sl(#()) sl(#())) -∗
        simE Ψ π (.freeN sl(#n) sl(#lₜ)) (.freeN sl(#n) sl(#lₛ))) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.freeN t₁ t₂) (.freeN s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, Hv₁⟩
  discr_source
  icases genValRel_loc_source $$ Hv₂ with ⟨%l, %rfl, Hrel⟩
  icases genValRel_litint_source $$ Hv₁ with %rfl
  iapply hfree _ _ _ _ _ ?_ $$ Ht Hrel
  · assumption
  iintro Ht
  sim_val
  imodintro
  iframe Ht
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.gen_refl.log_rel_load]
theorem logRel_load (o : Order) (t s : Expr)
    (hload : ∀ (lₜ lₛ : Loc) π Ψ, ⊢ threadOwn π -∗ R lₜ lₛ -∗
      (∀ v w, threadOwn π -∗ vrel v w -∗ simE Ψ π (.val v) (.val w)) -∗
      simE Ψ π (.load o sl(#lₜ)) (.load o sl(#lₛ))) :
    ⊢ lrel t s -∗ lrel (.load o t) (.load o s) := by
  unfold genLogRel
  iintro #IH !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t) (substMap _ s) IH $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ (fun _ h => h) $$ Hs
  iintro %v %w ⟨Ht, Hv⟩
  discr_source
  icases genValRel_loc_source $$ Hv with ⟨%l, %rfl, Hrel⟩
  iapply hload _ _ _ _ $$ Ht Hrel
  iintro %t' %s' Ht Hrel
  sim_val
  imodintro
  iframe Ht Hrel

@[rocq_alias simuliris.simulang.gen_refl.log_rel_store]
theorem logRel_store (o : Order) (t₁ s₁ t₂ s₂ : Expr)
    (hstore : ∀ (lₜ lₛ : Loc) (w v : Val) π Ψ,
      ⊢ threadOwn π -∗ R lₜ lₛ -∗ vrel v w -∗
        (threadOwn π -∗ simE Ψ π sl(#()) sl(#())) -∗
        simE Ψ π (.store o sl(#lₜ) (.val v)) (.store o sl(#lₛ) (.val w))) :
    ⊢ lrel t₁ s₁ -∗ lrel t₂ s₂ -∗ lrel (.store o t₁ t₂) (.store o s₁ s₂) := by
  unfold genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₂ %w₂ ⟨Ht, Hv₂⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] Ht
  · iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  iintro %v₁ %w₁ ⟨Ht, Hv₁⟩
  discr_source
  icases genValRel_loc_source $$ Hv₁ with ⟨%l, %rfl, Hrel⟩
  iapply hstore _ _ _ _ _ _ $$ Ht Hrel Hv₂
  iintro Ht
  sim_val
  imodintro
  iframe Ht
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.gen_refl.log_rel_val]
theorem logRel_val (v w : Val) : ⊢ vrel v w -∗ lrel (.val v) (.val w) := by
  unfold genLogRel
  iintro #Hv !> %π %xs Hs Ht
  dsimp only [Language.substMap, Language.freeVars, simpLang, freeVars, substMap]
  sim_val
  imodintro
  iframe Ht Hv

end LogRel
end Simuliris.SimuLang
