/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/proofmode.v at 669e5f6.

Environment handling adapts Iris/HeapLang/ProofMode.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
-/
module

public import Iris.ProofMode
public import Simuliris.Iris.SimProof
public import Simuliris.Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.ClassInstances
public meta import Lean.Elab.Tactic

/-! SimuLang proof-mode rules and tactics. As in Iris-Lean's HeapLang,
the environment is its separating conjunction. Tactics supply checked
splits for hypotheses they remove, update or restore. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Iris Iris.BI

section Sim
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)

local notation "tred" => targetRed (Λ := simpLang)
local notation "sred" => sourceRed (Λ := simpLang)
local notation "simE" => simExpr (Λ := simpLang)
local notation "simV" => sim (Λ := simpLang)

@[rocq_alias simuliris.simulang.proofmode.tac_sim_expr_eval]
theorem tac_sim_expr_eval {π : ThreadId} {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ eₜ' eₛ eₛ' : Expr}
    (ht : let eₜ'' := eₜ'; eₜ = eₜ'') (hs : let eₛ'' := eₛ'; eₛ = eₛ'')
    (h : Δ ⊢ simE Φ π eₜ' eₛ') :
    Δ ⊢ simE Φ π eₜ eₛ := by
  subst eₜ eₛ
  exact h

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_expr_eval]
theorem tac_target_red_expr_eval {Δ : IProp GF} {Ψ : Expr → IProp GF} {eₜ eₜ' : Expr}
    (ht : let eₜ'' := eₜ'; eₜ = eₜ'') (h : Δ ⊢ tred eₜ' Ψ) : Δ ⊢ tred eₜ Ψ := by
  subst eₜ
  exact h

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_expr_eval]
theorem tac_source_red_expr_eval {π : ThreadId} {Δ : IProp GF} {Ψ : Expr → IProp GF} {eₛ eₛ' : Expr}
    (hs : let eₛ'' := eₛ'; eₛ = eₛ'') (h : Δ ⊢ sred eₛ' π Ψ) : Δ ⊢ sred eₛ π Ψ := by
  subst eₛ
  exact h

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_pure]
theorem tac_target_red_pure {Δ : IProp GF} {n : Nat} {eₜ eₜ' : Expr} {Kₜ : Ectx}
    {Ψ : Expr → IProp GF} {φ : Prop} (hp : PureExec (Λ := simpLang) φ n eₜ eₜ') (hφ : φ)
    (h : Δ ⊢ tred (fill Kₜ eₜ') Ψ) : Δ ⊢ tred (fill Kₜ eₜ) Ψ :=
  h.trans (targetRed_lift_pure (Λ := simpLang) Ψ n _ _ φ (pure_exec_ctx Kₜ φ n _ _ hp) hφ)

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_pure]
theorem tac_source_red_pure {π : ThreadId} {Δ : IProp GF} {n : Nat} {eₛ eₛ' : Expr} {Kₛ : Ectx}
    {Ψ : Expr → IProp GF} {φ : Prop} (hp : PureExec (Λ := simpLang) φ n eₛ eₛ') (hφ : φ)
    (h : Δ ⊢ sred (fill Kₛ eₛ') π Ψ) : Δ ⊢ sred (fill Kₛ eₛ) π Ψ :=
  h.trans (sourceRed_lift_pure (Λ := simpLang) π Ψ n _ _ φ (pure_exec_ctx Kₛ φ n _ _ hp) hφ)

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_base]
theorem tac_target_red_base {eₜ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ |==> Ψ eₜ) : Δ ⊢ tred eₜ Ψ :=
  h.trans (targetRed_base (Λ := simpLang) Ψ eₜ)

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_base_no_bupd]
theorem tac_target_red_base_no_bupd {eₜ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ Ψ eₜ) : Δ ⊢ tred eₜ Ψ :=
  h.trans (bupd_intro.trans (targetRed_base (Λ := simpLang) Ψ eₜ))

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_base]
theorem tac_source_red_base {π : ThreadId} {eₛ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ |==> Ψ eₛ) : Δ ⊢ sred eₛ π Ψ :=
  h.trans (sourceRed_base (Λ := simpLang) Ψ eₛ π)

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_base_no_bupd]
theorem tac_source_red_base_no_bupd {π : ThreadId} {eₛ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ Ψ eₛ) : Δ ⊢ sred eₛ π Ψ :=
  h.trans (bupd_intro.trans (sourceRed_base (Λ := simpLang) Ψ eₛ π))

@[rocq_alias simuliris.simulang.proofmode.tac_sim_value]
theorem tac_sim_value {π : ThreadId} {vₜ vₛ : Val} {Φ : Val → Val → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ |==> Φ vₜ vₛ) : Δ ⊢ simV Φ π (.val vₜ) (.val vₛ) :=
  h.trans ((wand_entails (sim_value (Λ := simpLang) (fun v w => iprop(|==> Φ v w)) π vₜ vₛ)).trans
    (sim_bupd (Λ := simpLang) Φ π _ _))

@[rocq_alias simuliris.simulang.proofmode.tac_sim_value_no_bupd]
theorem tac_sim_value_no_bupd {π : ThreadId} {vₜ vₛ : Val} {Φ : Val → Val → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ Φ vₜ vₛ) : Δ ⊢ simV Φ π (.val vₜ) (.val vₛ) :=
  h.trans (wand_entails (sim_value (Λ := simpLang) Φ π vₜ vₛ))

@[rocq_alias simuliris.simulang.proofmode.tac_sim_bind]
theorem tac_sim_bind {π : ThreadId} {Kₜ Kₛ : Ectx} {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ : Expr} {fₜ : Expr → Expr} {eₛ : Expr} {fₛ : Expr → Expr}
    (ht : fₜ = fun t => fill Kₜ t) (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ simV (fun t u => simE Φ π (fₜ (.val t)) (fₛ (.val u))) π eₜ eₛ) :
    Δ ⊢ simE Φ π (fill Kₜ eₜ) (fill Kₛ eₛ) := by
  subst fₜ fₛ
  exact h.trans (sim_bind (Λ := simpLang) eₜ eₛ Kₜ Kₛ Φ π)

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_bind]
theorem tac_target_red_bind {Kₜ : Ectx} {eₜ : Expr} {fₜ : Expr → Expr}
    {Ψ : Expr → IProp GF} {Δ : IProp GF} (ht : fₜ = fun t => fill Kₜ t)
    (h : Δ ⊢ tred eₜ (fun t => tred (fₜ t) Ψ)) : Δ ⊢ tred (fill Kₜ eₜ) Ψ := by
  subst fₜ
  exact h.trans (targetRed_bind (Λ := simpLang) eₜ Kₜ Ψ)

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_bind]
theorem tac_source_red_bind {π : ThreadId} {Kₛ : Ectx} {eₛ : Expr} {fₛ : Expr → Expr}
    {Ψ : Expr → IProp GF} {Δ : IProp GF} (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ sred eₛ π (fun u => sred (fₛ u) π Ψ)) : Δ ⊢ sred (fill Kₛ eₛ) π Ψ := by
  subst fₛ
  exact h.trans (sourceRed_bind (Λ := simpLang) eₛ Kₛ π Ψ)

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_allocN]
theorem tac_target_red_allocN {n : Int} {v : Val} {K : Ectx} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (hn : 0 < n)
    (h : ∀ l : Loc, (Δ ∗ † l …t n.toNat) ∗ l ↦t∗ List.replicate n.toNat v ⊢
      tred (fill K sl(#l)) Ψ) :
    Δ ⊢ tred (fill K (.allocN sl(#n) (.val v))) Ψ := by
  iintro HΔ
  iapply targetRed_bind (Λ := simpLang) _ K
  iapply targetRed_allocN n v _ hn
  iintro %l Hl Hn
  iapply targetRed_base
  imodintro
  iapply h l
  iframe HΔ Hn Hl

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_allocN]
theorem tac_source_red_allocN {π : ThreadId} {n : Int} {v : Val} {K : Ectx} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    [SHeapInvSupportsAlloc (GF := GF)]
    (hn : 0 < n)
    (h : ∀ l : Loc, (Δ ∗ † l …s n.toNat) ∗ l ↦s∗ List.replicate n.toNat v ⊢
      sred (fill K sl(#l)) π Ψ) :
    Δ ⊢ sred (fill K (.allocN sl(#n) (.val v))) π Ψ := by
  iintro HΔ
  iapply sourceRed_bind (Λ := simpLang) _ K
  iapply sourceRed_allocN π n v _ hn
  iintro %l Hl Hn
  iapply sourceRed_base
  imodintro
  iapply h l
  iframe HΔ Hn Hl

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_alloc]
theorem tac_target_red_alloc {v : Val} {K : Ectx} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : ∀ l : Loc, (Δ ∗ † l …t 1) ∗ l ↦t v ⊢
      tred (fill K sl(#l)) Ψ) :
    Δ ⊢ tred (fill K (.allocN sl(#1) (.val v))) Ψ := by
  iintro HΔ
  iapply targetRed_bind (Λ := simpLang) _ K
  iapply targetRed_alloc v _
  iintro %l Hl Hn
  iapply targetRed_base
  imodintro
  iapply h l
  iframe HΔ Hn Hl

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_alloc]
theorem tac_source_red_alloc {π : ThreadId} {v : Val} {K : Ectx} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    [SHeapInvSupportsAlloc (GF := GF)]
    (h : ∀ l : Loc, (Δ ∗ † l …s 1) ∗ l ↦s v ⊢
      sred (fill K sl(#l)) π Ψ) :
    Δ ⊢ sred (fill K (.allocN sl(#1) (.val v))) π Ψ := by
  iintro HΔ
  iapply sourceRed_bind (Λ := simpLang) _ K
  iapply sourceRed_alloc π v _
  iintro %l Hl Hn
  iapply sourceRed_base
  imodintro
  iapply h l
  iframe HΔ Hn Hl

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_free]
theorem tac_target_red_free {l : Loc} {v : Val} {K : Ectx} {Ψ : Expr → IProp GF}
    {Δ Δ' Δ'' : IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ l ↦t v) (hj : Δ' ⊣⊢ Δ'' ∗ † l …t 1)
    (h : Δ'' ⊢ tred (fill K sl(#())) Ψ) :
    Δ ⊢ tred (fill K (.freeN sl(#1) sl(#l))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine hi.mp.trans ((sep_mono_left hj.mp).trans ?_)
  iintro ⟨⟨HΔ, Hn⟩, Hl⟩
  iapply targetRed_free v l _ $$ Hl Hn
  iintro -
  iapply targetRed_base
  imodintro
  iapply h $$ HΔ

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_free]
theorem tac_source_red_free {π : ThreadId} {l : Loc} {v : Val} {K : Ectx} {Ψ : Expr → IProp GF}
    {Δ Δ' Δ'' : IProp GF} [SHeapInvSupportsFree (GF := GF)]
    (hi : Δ ⊣⊢ Δ' ∗ l ↦s v) (hj : Δ' ⊣⊢ Δ'' ∗ † l …s 1)
    (h : Δ'' ⊢ sred (fill K sl(#())) π Ψ) :
    Δ ⊢ sred (fill K (.freeN sl(#1) sl(#l))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine hi.mp.trans ((sep_mono_left hj.mp).trans ?_)
  iintro ⟨⟨HΔ, Hn⟩, Hl⟩
  iapply sourceRed_free π v l _ $$ Hl Hn
  iintro -
  iapply sourceRed_base
  imodintro
  iapply h $$ HΔ

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_freeN]
theorem tac_target_red_freeN {l : Loc} {n : Int} {vs : List Val} {K : Ectx} {Ψ : Expr → IProp GF}
    {Δ Δ' Δ'' : IProp GF}
    (hn : n = vs.length)
    (hi : Δ ⊣⊢ Δ' ∗ l ↦t∗ vs) (hj : Δ' ⊣⊢ Δ'' ∗ † l …t n.toNat)
    (h : Δ'' ⊢ tred (fill K sl(#())) Ψ) :
    Δ ⊢ tred (fill K (.freeN sl(#n) sl(#l))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine hi.mp.trans ((sep_mono_left hj.mp).trans ?_)
  iintro ⟨⟨HΔ, Hn⟩, Hl⟩
  iapply targetRed_freeN vs l n _ hn $$ Hl Hn
  iintro -
  iapply targetRed_base
  imodintro
  iapply h $$ HΔ

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_freeN]
theorem tac_source_red_freeN {π : ThreadId} {l : Loc} {n : Int} {vs : List Val} {K : Ectx} {Ψ : Expr → IProp GF}
    {Δ Δ' Δ'' : IProp GF} [SHeapInvSupportsFree (GF := GF)]
    (hn : n = vs.length)
    (hi : Δ ⊣⊢ Δ' ∗ l ↦s∗ vs) (hj : Δ' ⊣⊢ Δ'' ∗ † l …s n.toNat)
    (h : Δ'' ⊢ sred (fill K sl(#())) π Ψ) :
    Δ ⊢ sred (fill K (.freeN sl(#n) sl(#l))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine hi.mp.trans ((sep_mono_left hj.mp).trans ?_)
  iintro ⟨⟨HΔ, Hn⟩, Hl⟩
  iapply sourceRed_freeN vs π l n _ hn $$ Hl Hn
  iintro -
  iapply sourceRed_base
  imodintro
  iapply h $$ HΔ

@[rocq_alias simuliris.simulang.proofmode.target_red_load]
theorem targetRed_load (o : Order) (l : Loc) (q : Qp) (v : Val) (Ψ : Expr → IProp GF)
    (ho : o = .sc ∨ o = .na1) :
    ⊢ l ↦t{q} v -∗ (l ↦t{q} v -∗ tred (.val v) Ψ) -∗ tred (.load o sl(#l)) Ψ := by
  rcases ho with rfl | rfl
  · exact targetRed_load_sc l q v Ψ
  · exact targetRed_load_na l q v Ψ

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_loadsc]
theorem tac_target_red_loadsc {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {l : Loc} {q : Qp} {v : Val}
    {Ψ : Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (l ↦t{q} v)) (h : Δ ⊢ tred (fill K (.val v)) Ψ) :
    Δ ⊢ tred (fill K (.load .sc sl(#l))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine wand_apply (wand_entails (targetRed_load_sc l q v _)) ?_
  refine (lookup_split hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (targetRed_base (Λ := simpLang)
    (fun e => tred (fill K e) Ψ) _))

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_loadna]
theorem tac_target_red_loadna {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {l : Loc} {v : Val}
    {Ψ : Expr → IProp GF} {q : Qp}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (l ↦t{q} v)) (h : Δ ⊢ tred (fill K (.val v)) Ψ) :
    Δ ⊢ tred (fill K (.load .na1 sl(#l))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine wand_apply (wand_entails (targetRed_load_na l q v _)) ?_
  refine (lookup_split hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (targetRed_base (Λ := simpLang)
    (fun e => tred (fill K e) Ψ) _))

@[rocq_alias simuliris.simulang.proofmode.source_red_load]
theorem sourceRed_load (π : ThreadId) (o : Order) (l : Loc) (q : Qp) (v : Val) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsLoad (GF := GF) o] (ho : o = .sc ∨ o = .na1) :
    ⊢ l ↦s{q} v -∗ (l ↦s{q} v -∗ sred (.val v) π Ψ) -∗ sred (.load o sl(#l)) π Ψ := by
  rcases ho with rfl | rfl
  · exact sourceRed_load_sc π l q v Ψ
  · exact sourceRed_load_na π l v Ψ q

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_loadsc]
theorem tac_source_red_loadsc {π : ThreadId} {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {l : Loc} {q : Qp} {v : Val}
    {Ψ : Expr → IProp GF} [SHeapInvSupportsLoad (GF := GF) .sc]
    (hi : Δ ⊣⊢ Δ' ∗ □?b (l ↦s{q} v)) (h : Δ ⊢ sred (fill K (.val v)) π Ψ) :
    Δ ⊢ sred (fill K (.load .sc sl(#l))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine wand_apply (wand_entails (sourceRed_load_sc π l q v _)) ?_
  refine (lookup_split hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (sourceRed_base (Λ := simpLang)
    (fun e => sred (fill K e) π Ψ) _ π))

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_loadna]
theorem tac_source_red_loadna {π : ThreadId} {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {l : Loc} {v : Val}
    {Ψ : Expr → IProp GF} {q : Qp} [SHeapInvSupportsLoad (GF := GF) .na1]
    (hi : Δ ⊣⊢ Δ' ∗ □?b (l ↦s{q} v)) (h : Δ ⊢ sred (fill K (.val v)) π Ψ) :
    Δ ⊢ sred (fill K (.load .na1 sl(#l))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine wand_apply (wand_entails (sourceRed_load_na π l v _ q)) ?_
  refine (lookup_split hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (sourceRed_base (Λ := simpLang)
    (fun e => sred (fill K e) π Ψ) _ π))

@[rocq_alias simuliris.simulang.proofmode.target_red_store]
theorem targetRed_store (l : Loc) (v v' : Val) (o : Order) (Ψ : Expr → IProp GF)
    (ho : o = .sc ∨ o = .na1) :
    ⊢ l ↦t v' -∗ (l ↦t v -∗ tred sl(#()) Ψ) -∗ tred (.store o sl(#l) (.val v)) Ψ := by
  rcases ho with rfl | rfl
  · exact targetRed_store_sc l v v' Ψ
  · exact targetRed_store_na l v v' Ψ

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_store]
theorem tac_target_red_store {Δ Δ' : IProp GF} {K : Ectx} {l : Loc} {v v' : Val}
    {o : Order} {Ψ : Expr → IProp GF}
    (ho : o = .sc ∨ o = .na1) (hi : Δ ⊣⊢ Δ' ∗ l ↦t v)
    (h : Δ' ∗ l ↦t v' ⊢ tred (fill K sl(#())) Ψ) :
    Δ ⊢ tred (fill K (.store o sl(#l) (.val v'))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine wand_apply (wand_entails (targetRed_store l v' v o _ ho)) ?_
  refine (replace_spatial _ hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (targetRed_base (Λ := simpLang)
    (fun e => tred (fill K e) Ψ) _))

@[rocq_alias simuliris.simulang.proofmode.source_red_store]
theorem sourceRed_store (π : ThreadId) (l : Loc) (v v' : Val) (o : Order) (Ψ : Expr → IProp GF)
    [SHeapInvSupportsStore (GF := GF) o] (ho : o = .sc ∨ o = .na1) :
    ⊢ l ↦s v' -∗ (l ↦s v -∗ sred sl(#()) π Ψ) -∗ sred (.store o sl(#l) (.val v)) π Ψ := by
  rcases ho with rfl | rfl
  · exact sourceRed_store_sc π l v v' Ψ
  · exact sourceRed_store_na π l v v' Ψ

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_store]
theorem tac_source_red_store {π : ThreadId} {Δ Δ' : IProp GF} {K : Ectx} {l : Loc} {v v' : Val}
    {o : Order} {Ψ : Expr → IProp GF} [SHeapInvSupportsStore (GF := GF) o]
    (ho : o = .sc ∨ o = .na1) (hi : Δ ⊣⊢ Δ' ∗ l ↦s v)
    (h : Δ' ∗ l ↦s v' ⊢ sred (fill K sl(#())) π Ψ) :
    Δ ⊢ sred (fill K (.store o sl(#l) (.val v'))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine wand_apply (wand_entails (sourceRed_store π l v' v o _ ho)) ?_
  refine (replace_spatial _ hi).trans (sep_mono_right (wand_mono .rfl ?_))
  exact h.trans (bupd_intro.trans (sourceRed_base (Λ := simpLang)
    (fun e => sred (fill K e) π Ψ) _ π))

@[rocq_alias simuliris.simulang.proofmode.tac_target_red_call]
theorem tac_target_red_call {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {f : FName}
    {v : Val} {fn : Func} {Ψ : Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (f @ₜ fn)) (h : Δ ⊢ tred (fill K (applyFunc fn v)) Ψ) :
    Δ ⊢ tred (fill K (.call sl(f#f) (.val v))) Ψ := by
  refine .trans ?_ (targetRed_bind (Λ := simpLang) _ K Ψ)
  refine wand_apply (wand_entails (targetRed_call f fn v _)) ?_
  refine (lookup_split hi).trans ?_
  iintro ⟨#Hf, He⟩
  iframe Hf
  iapply targetRed_base
  imodintro
  iapply h
  iapply He $$ Hf

@[rocq_alias simuliris.simulang.proofmode.tac_source_red_call]
theorem tac_source_red_call {π : ThreadId} {Δ Δ' : IProp GF} {K : Ectx} {b : Bool} {f : FName}
    {v : Val} {fn : Func} {Ψ : Expr → IProp GF}
    (hi : Δ ⊣⊢ Δ' ∗ □?b (f @ₛ fn)) (h : Δ ⊢ sred (fill K (applyFunc fn v)) π Ψ) :
    Δ ⊢ sred (fill K (.call sl(f#f) (.val v))) π Ψ := by
  refine .trans ?_ (sourceRed_bind (Λ := simpLang) _ K π Ψ)
  refine wand_apply (wand_entails (sourceRed_call π f fn v _)) ?_
  refine (lookup_split hi).trans ?_
  iintro ⟨#Hf, He⟩
  iframe Hf
  iapply sourceRed_base
  imodintro
  iapply h
  iapply He $$ Hf

@[rocq_alias simuliris.simulang.proofmode.tac_to_target]
theorem tac_to_target {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF}
    (h : Δ ⊢ tred eₜ (fun t => simE Φ π t eₛ)) :
    Δ ⊢ simE Φ π eₜ eₛ :=
  h.trans (targetRed_simExpr (Λ := simpLang) eₛ eₜ Φ π)

@[rocq_alias simuliris.simulang.proofmode.tac_to_source]
theorem tac_to_source {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF}
    (h : Δ ⊢ sred eₛ π (fun u => simE Φ π eₜ u)) :
    Δ ⊢ simE Φ π eₜ eₛ :=
  h.trans (sourceRed_simExpr (Λ := simpLang) eₛ eₜ Φ π)

@[rocq_alias simuliris.simulang.proofmode.tac_target_to_sim]
theorem tac_target_to_sim {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF}
    (h : Δ ⊢ simE Φ π eₜ eₛ) :
    Δ ⊢ tred eₜ (fun t => simE Φ π t eₛ) :=
  h.trans (bupd_intro.trans (targetRed_base (Λ := simpLang)
    (fun t => simE Φ π t eₛ) eₜ))

@[rocq_alias simuliris.simulang.proofmode.tac_source_to_sim]
theorem tac_source_to_sim {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF}
    (h : Δ ⊢ simE Φ π eₜ eₛ) :
    Δ ⊢ sred eₛ π (fun u => simE Φ π eₜ u) :=
  h.trans (bupd_intro.trans (sourceRed_base (Λ := simpLang)
    (fun u => simE Φ π eₜ u) eₛ π))

@[rocq_alias simuliris.simulang.proofmode.tac_sim_expr_to_sim]
theorem tac_sim_expr_to_sim {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Val → Val → IProp GF}
    (h : Δ ⊢ simV Φ π eₜ eₛ) : Δ ⊢ simE (liftPost (Λ := simpLang) Φ) π eₜ eₛ := h

@[rocq_alias simuliris.simulang.proofmode.tac_sim_to_sim_expr]
theorem tac_sim_to_sim_expr {π : ThreadId} {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Val → Val → IProp GF}
    (h : Δ ⊢ simE (liftPost (Λ := simpLang) Φ) π eₜ eₛ) : Δ ⊢ simV Φ π eₜ eₛ := h

end Sim

end Simuliris.SimuLang

namespace Simuliris.SimuLang.SimProof

meta section
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

export SimTactic (Judgment judgment? current expect inProofMode applyRule absorbsUpdate
  evalExpr onContinuation simArgs redArgs)

@[rocq_alias simuliris.simulang.proofmode.to_sim]
def toSim : TacticM Unit :=
  SimTactic.toSim ``tac_sim_to_sim_expr ``tac_target_to_sim ``tac_source_to_sim

elab &"to_sim" : tactic => toSim

@[rocq_alias simuliris.simulang.proofmode.to_target]
def toTarget : TacticM Unit := do
  unless judgment? (← current).goal == some .target do
    toSim
    applyRule ``tac_to_target

elab &"to_target" : tactic => toTarget

@[rocq_alias simuliris.simulang.proofmode.to_source]
def toSource : TacticM Unit := do
  unless judgment? (← current).goal == some .source do
    toSim
    applyRule ``tac_to_source

elab &"to_source" : tactic => toSource

@[rocq_alias simuliris.simulang.proofmode.solve_vals_compare_safe]
def solveValsCompareSafe : TacticM Unit := do
  let done ← `(tactic| first | assumption | rfl | trivial | decide)
  evalTactic (← `(tactic| first | $done:tactic | left; $done:tactic | right; $done:tactic))

elab &"solve_vals_compare_safe" : tactic => solveValsCompareSafe

def valueOf (e : Expr) : MetaM Expr := do
  let e ← whnf e
  unless e.isAppOf ``SimpLang.Expr.val do throwError "expected a SimuLang value, got {e}"
  return e.appArg!

@[rocq_alias simuliris.simulang.proofmode.sim_value_head]
def simValueHead : TacticM Unit := withMainContext do
  let (post, target, source) ← simArgs (← expect .sim)
  let t ← valueOf target
  let u ← valueOf source
  let rule := if absorbsUpdate (mkApp2 post t u) .sim then
    ``tac_sim_value_no_bupd else ``tac_sim_value
  applyRule rule [(`vₜ, t), (`vₛ, u)]

elab &"sim_value_head" : tactic => simValueHead

def exprSimp : TacticM (TSyntax `tactic) :=
  `(tactic| simp (config := { failIfUnchanged := false, decide := true }) only
    [SimpLang.fill, List.foldl_cons, List.foldl_nil, flip, SimpLang.fillItem,
      SimpLang.ofVal, applyFunc_mk, subst'_named, subst'_anon, id_eq, Int.reduceAdd, Int.reduceSub,
      Int.reduceMul, Int.reduceNeg, Int.reduceLT, Int.reduceLE, Int.reduceEq,
      Int.natCast_pos, Nat.succ_pos, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false])

def simExprEval : Syntax → TacticM Unit :=
  SimTactic.simExprEval ``tac_sim_expr_eval

elab &"sim_expr_eval" tac:tactic : tactic => simExprEval tac

@[rocq_alias simuliris.simulang.proofmode.sim_expr_simpl]
def simExprSimpl : TacticM Unit := do simExprEval (← exprSimp)

elab &"sim_expr_simpl" : tactic => simExprSimpl

@[rocq_alias simuliris.simulang.proofmode.sim_finish]
def simFinish : TacticM Unit :=
  SimTactic.simFinish simExprSimpl ``tac_sim_expr_to_sim

elab &"sim_finish" : tactic => simFinish

def redExprEval : Judgment → Syntax → TacticM Unit :=
  SimTactic.redExprEval ``tac_target_red_expr_eval ``tac_source_red_expr_eval

elab &"target_red_expr_eval" tac:tactic : tactic => redExprEval .target tac

@[rocq_alias simuliris.simulang.proofmode.target_expr_simpl]
def targetExprSimpl : TacticM Unit := do
  redExprEval .target (← exprSimp)
  simplSubst

elab &"target_expr_simpl" : tactic => targetExprSimpl

@[rocq_alias simuliris.simulang.proofmode.target_value_head]
def targetValueHead : TacticM Unit := withMainContext do
  let (e, post) ← redArgs (← expect .target)
  let v ← valueOf e
  applyRule (if absorbsUpdate (mkApp post (mkApp (mkConst ``SimpLang.Expr.val) v)) .target
    then ``tac_target_red_base_no_bupd else ``tac_target_red_base)

elab &"target_value_head" : tactic => targetValueHead

@[rocq_alias simuliris.simulang.proofmode.target_finish]
def targetFinish : TacticM Unit := do
  targetExprSimpl
  if let some _ ← observing? targetValueHead then
    if let some .simExpr := judgment? (← current).goal then simFinish

elab &"target_finish" : tactic => targetFinish

elab &"source_red_expr_eval" tac:tactic : tactic => redExprEval .source tac

@[rocq_alias simuliris.simulang.proofmode.source_expr_simpl]
def sourceExprSimpl : TacticM Unit := do
  redExprEval .source (← exprSimp)
  simplSubst

elab &"source_expr_simpl" : tactic => sourceExprSimpl

@[rocq_alias simuliris.simulang.proofmode.source_value_head]
def sourceValueHead : TacticM Unit := withMainContext do
  let (e, post) ← redArgs (← expect .source)
  let v ← valueOf e
  if absorbsUpdate (mkApp post (mkApp (mkConst ``SimpLang.Expr.val) v)) .source then
    applyRule ``tac_source_red_base_no_bupd
  else
    applyRule ``tac_source_red_base
    evalTactic (← `(tactic| try iintro %_ %_))

elab &"source_value_head" : tactic => sourceValueHead

@[rocq_alias simuliris.simulang.proofmode.source_finish]
def sourceFinish : TacticM Unit := do
  sourceExprSimpl
  if let some _ ← observing? sourceValueHead then
    if let some .simExpr := judgment? (← current).goal then simFinish

elab &"source_finish" : tactic => sourceFinish

@[rocq_alias simuliris.simulang.proofmode.sim_val]
def simVal : TacticM Unit := do
  simFinish
  simValueHead

elab &"sim_val" : tactic => simVal

def focusExpr (stx : Syntax) : TacticM Q(SimpLang.Expr) :=
  SimTactic.focusExpr q(SimpLang.Expr) stx

def selectSide (k : Judgment) : TacticM Unit :=
  if k == .target then toTarget else toSource

def finishSide (k : Judgment) : TacticM Unit :=
  if k == .target then targetFinish else sourceFinish

def simplifySide (k : Judgment) : TacticM Unit :=
  if k == .target then targetExprSimpl else sourceExprSimpl

/-- Qq patterns and instance search use restricted transparency. Expose
the chosen operation and its value operands as Rocq conversion does.
Leave non-value subexpressions and suspended bodies alone. -/
def exposeStep (e : Q(SimpLang.Expr)) : MetaM Q(SimpLang.Expr) := do
  let constructorOf (a : Expr) : MetaM Expr := do
    let v ← whnf a
    return if ← isConstructorApp v then v else a
  let op ← whnf e
  unless ← isConstructorApp op do return e
  let args ← op.getAppArgs.mapM fun a => do
    let ty ← whnf (← inferType a)
    -- Equality has a different side condition from ordinary binary operations.
    if ty.isConstOf ``SimpLang.BinOp || ty.isConstOf ``Simuliris.Binder then
      return ← constructorOf a
    unless ty.isConstOf ``SimpLang.Expr do return a
    let arg ← whnf a
    unless arg.isAppOf ``SimpLang.Expr.val do return a
    let v ← constructorOf arg.appArg!
    unless v.isAppOf ``SimpLang.Val.lit do return mkApp arg.appFn! v
    let mut lit ← constructorOf v.appArg!
    if op.isAppOf ``SimpLang.Expr.ite && lit.isAppOf ``SimpLang.BaseLit.bool then
      lit := mkApp lit.appFn! (← constructorOf lit.appArg!)
    return mkApp arg.appFn! (mkApp v.appFn! lit)
  return mkAppN op.getAppFn args

/-- A single step can leave a pure side condition. Iterated stepping
only succeeds when this condition was discharged. -/
def pureStep (k : Judgment) (pat : Syntax) (autoStep := false) (unroll := false) :
    TacticM Unit := withMainContext do
  selectSide k
  simplifySide k
  let (e, _) ← redArgs (← expect k)
  let focus ← focusExpr pat
  let some _ ← reshapeExpr (m := TacticM) e fun K t => do
    guard (← withAssignableSyntheticOpaque (isDefEq focus t))
    let t ← exposeStep t
    let (hp, pending) ← if unroll then do
        let ~q(SimpLang.Expr.while_ $c $b) := t | failure
        pure (q(pure_while $c $b), [])
      else do
        let φ ← mkFreshExprMVarQ q(Prop)
        let n ← mkFreshExprMVarQ q(Nat)
        let t' ← mkFreshExprMVarQ q(SimpLang.Expr)
        let (hp, goals) ← ProofMode.synthInstance q(PureExec (Λ := simpLang) $φ $n $t $t')
        pure (hp, goals.toList)
    let φ := (← instantiateMVars (← inferType hp)).getAppArgs[1]!
    let cond ← mkFreshExprSyntheticOpaqueMVar φ
    let solved ← observing? do
      let gs ← run cond.mvarId! (withoutRecover solveValsCompareSafe)
      guard gs.isEmpty
    let extras ← pending.filterM (fun m => return !(← m.isAssigned))
    guard (!autoStep || (solved.isSome && extras.isEmpty))
    let kr := if k == .target then `Kₜ else `Kₛ
    let rule := if k == .target then ``tac_target_red_pure else ``tac_source_red_pure
    applyRule rule [(kr, K), (`hp, hp), (`hφ, cond)]
    finishSide k
    let rest ← getGoals
    setGoals ((if solved.isNone then [cond.mvarId!] else []) ++ rest ++ extras)
  | throwError "cannot reduce {focus} in {e}"

elab &"target_pure" pat:term:max : tactic => pureStep .target pat

elab &"target_while" : tactic => do pureStep .target (← `(SimpLang.Expr.while_ _ _)) false true

macro &"target_if" : tactic =>
  `(tactic| target_pure (.ite _ _ _))

macro &"target_if_true" : tactic =>
  `(tactic| target_pure (.ite sl(#true) _ _))

macro &"target_if_false" : tactic =>
  `(tactic| target_pure (.ite sl(#false) _ _))

macro &"target_unop" : tactic =>
  `(tactic| target_pure (.unOp _ _))

macro &"target_binop" : tactic =>
  `(tactic| target_pure (.binOp _ _ _))

macro &"target_op" : tactic =>
  `(tactic| first | target_unop | target_binop)

macro &"target_let" : tactic =>
  `(tactic| target_pure (.let_ (.named _) _ _))

macro &"target_seq" : tactic =>
  `(tactic| target_pure (.let_ .anon _ _))

macro &"target_proj" : tactic =>
  `(tactic| first | target_pure (.fst _) | target_pure (.snd _))

macro &"target_match" : tactic =>
  `(tactic| target_pure (.match_ _ _ _ _ _))

macro &"target_inj" : tactic =>
  `(tactic| first | target_pure (.injL _) | target_pure (.injR _))

macro &"target_pair" : tactic =>
  `(tactic| target_pure (.pair _ _))

def pures (k : Judgment) : TacticM Unit := do
  let mut progress := false
  repeat
    let pat ← `(_)
    if let some _ ← observing? (pureStep k pat true) then
      progress := true
    else break
  unless progress do finishSide k

@[rocq_alias simuliris.simulang.proofmode.target_pures]
def targetPures : TacticM Unit := pures .target

elab &"target_pures" : tactic => targetPures

elab &"source_pure" pat:term:max : tactic => pureStep .source pat

elab &"source_while" : tactic => do pureStep .source (← `(SimpLang.Expr.while_ _ _)) false true

macro &"source_if" : tactic =>
  `(tactic| source_pure (.ite _ _ _))

macro &"source_if_true" : tactic =>
  `(tactic| source_pure (.ite sl(#true) _ _))

macro &"source_if_false" : tactic =>
  `(tactic| source_pure (.ite sl(#false) _ _))

macro &"source_unop" : tactic =>
  `(tactic| source_pure (.unOp _ _))

macro &"source_binop" : tactic =>
  `(tactic| source_pure (.binOp _ _ _))

macro &"source_op" : tactic =>
  `(tactic| first | source_unop | source_binop)

macro &"source_let" : tactic =>
  `(tactic| source_pure (.let_ (.named _) _ _))

macro &"source_seq" : tactic =>
  `(tactic| source_pure (.let_ .anon _ _))

macro &"source_proj" : tactic =>
  `(tactic| first | source_pure (.fst _) | source_pure (.snd _))

macro &"source_match" : tactic =>
  `(tactic| source_pure (.match_ _ _ _ _ _))

macro &"source_inj" : tactic =>
  `(tactic| first | source_pure (.injL _) | source_pure (.injR _))

macro &"source_pair" : tactic =>
  `(tactic| source_pure (.pair _ _))

@[rocq_alias simuliris.simulang.proofmode.source_pures]
def sourcePures : TacticM Unit := pures .source

elab &"source_pures" : tactic => sourcePures

@[rocq_alias simuliris.simulang.proofmode.sim_pures_int]
def simPuresInt : TacticM Unit := do
  evalTactic (← `(tactic| ((try target_pures); (try source_pures); try to_sim)))

elab &"sim_pures_int" : tactic => simPuresInt

@[rocq_alias simuliris.simulang.proofmode.sim_pures]
def simPures : TacticM Unit := do
  evalTactic (← `(tactic| ((try target_pures); (try source_pures); try (to_sim; sim_finish))))

elab &"sim_pures" : tactic => simPures

def atFocus {α : Type} (e : Q(SimpLang.Expr)) (pat : Option Q(SimpLang.Expr))
    (cont : Q(SimpLang.Ectx) → Q(SimpLang.Expr) → TacticM α) : TacticM α :=
  SimTactic.atFocus (reshapeExpr (m := TacticM)) e pat cont

def fillFunction (K : Q(SimpLang.Ectx)) : TacticM (Expr × Expr) := do
  let (f, h) ← evalExpr q(fun t => SimpLang.fill $K t) (← exprSimp)
  return (f, ← mkEqSymm h)

@[rocq_alias simuliris.simulang.proofmode.sim_bind_core]
def simBindCore (Kt Ks : Q(SimpLang.Ectx)) (t u : Q(SimpLang.Expr)) : TacticM Unit := do
  if Kt.isAppOf ``List.nil && Ks.isAppOf ``List.nil then return
  let (ft, ht) ← fillFunction Kt
  let (fs, hs) ← fillFunction Ks
  applyRule ``tac_sim_bind [(`Kₜ, Kt), (`Kₛ, Ks), (`eₜ, t), (`eₛ, u),
    (`fₜ, ft), (`fₛ, fs), (`ht, ht), (`hs, hs)]

elab &"sim_bind" pt:term:max ps:term:max : tactic => withMainContext do
  toSim
  let (_, target, source) ← simArgs (← expect .simExpr)
  let ft ← focusExpr pt
  let fs ← focusExpr ps
  atFocus target ft fun Kt t =>
    atFocus source fs fun Ks u => simBindCore Kt Ks t u

@[rocq_alias simuliris.simulang.proofmode.target_bind_core]
def targetBindCore (K : Q(SimpLang.Ectx)) (t : Q(SimpLang.Expr)) : TacticM Unit := do
  if K.isAppOf ``List.nil then return
  let (f, h) ← fillFunction K
  applyRule ``tac_target_red_bind [(`Kₜ, K), (`eₜ, t), (`fₜ, f), (`ht, h)]

elab &"target_bind" pat:term:max : tactic => withMainContext do
  toTarget
  let (e, _) ← redArgs (← expect .target)
  atFocus e (← focusExpr pat) targetBindCore

@[rocq_alias simuliris.simulang.proofmode.source_bind_core]
def sourceBindCore (K : Q(SimpLang.Ectx)) (u : Q(SimpLang.Expr)) : TacticM Unit := do
  if K.isAppOf ``List.nil then return
  let (f, h) ← fillFunction K
  applyRule ``tac_source_red_bind [(`Kₛ, K), (`eₛ, u), (`fₛ, f), (`hs, h)]

elab &"source_bind" pat:term:max : tactic => withMainContext do
  toSource
  let (e, _) ← redArgs (← expect .source)
  atFocus e (← focusExpr pat) sourceBindCore

/-- Apply the posed lemma after context selection, leaving its premises as
Iris proof-mode goals. The temporary name is removed even if persistent. -/
def applyHyp (ivar : IVarId) : TacticM Unit :=
  ProofModeM.runTactic `sim_apply fun m {hyps, goal, ..} => do
    unless (hyps.getDecl? ivar).isSome do throwIPMError "lost the application hypothesis"
    let ⟨_, rest, _, A, p, _, split⟩ := hyps.remove true ivar
    let pr ← iApply rest p A goal
    m.assign q($(split).mp.trans $pr)

/-- Pose the lemma once, then try it at each decomposition. Resolve the
constraints left by the lemma after the chosen application. -/
def applyOnce (k : Judgment) (lem : TSyntax `pmTerm)
    (onSuccess : IVarId → TacticM Unit) : TacticM Unit := do
  let pmt ← liftMacroM <| PMTerm.parse lem
  ProofModeM.runTactic `sim_apply fun m {bi, hyps, goal, ..} => do
    let ⟨_, rest, p, A, pose⟩ ← iHave hyps goal pmt true
    let ivar ← mkFreshIVarId (isTrue p)
    let ⟨_, posed, add⟩ := Hyps.add bi .anonymous ivar p A rest
    let next ← mkBIGoal posed goal
    let goals ← run next.mvarId! do
      let g ← expect k
      if k == .simExpr then
        let (_, target, source) ← simArgs g
        atFocus target none fun K t =>
          atFocus source none fun K' u => do
            simBindCore K K' t u
            onSuccess ivar
      else
        let (e, _) ← redArgs g
        atFocus e none fun K t => do
          if k == .target then targetBindCore K t else sourceBindCore K t
          onSuccess ivar
    modify fun st => { st with goals := st.goals ++ goals.toArray }
    m.assign q($pose ($(add).mp.trans $next))

/-- A failing success callback backtracks to the next context. Only after
all decompositions fail does the failure callback receive a continuation
that poses the original lemma again. A client may also finish without retrying. -/
partial def applyCore (k : Judgment) (lem : TSyntax `pmTerm) (onSuccess : IVarId → TacticM Unit)
    (onFailure : (Unit → TacticM Unit) → TacticM Unit) : TacticM Unit := focus do
  if k == .simExpr then toSim
  if let some _ ← observing? (withoutRecover (applyOnce k lem onSuccess)) then return
  onFailure fun _ => withIncRecDepth <| applyCore k lem onSuccess onFailure

def applyAndSimplify (k : Judgment) (h : IVarId) : TacticM Unit := do
  applyHyp h
  if k == .simExpr then evalTactic (← `(tactic| all_goals try sim_expr_simpl))
  else if k == .target then evalTactic (← `(tactic| all_goals try target_expr_simpl))
  else evalTactic (← `(tactic| all_goals try source_expr_simpl))

def cannotApply (lem : TSyntax `pmTerm) (_ : Unit → TacticM Unit) : TacticM Unit := do
  throwError "cannot apply {lem} to {(← current).goal}"

def retryAfterStep (k : Judgment) (lem : TSyntax `pmTerm) (retry : Unit → TacticM Unit) :
    TacticM Unit := do
  let before ← expect k
  if k == .simExpr then
    simPures
    toSim
    let after ← expect k
    if ← isDefEq before.goal after.goal then cannotApply lem retry
  else
    pureStep k (← `(_)) true
  retry ()

@[rocq_alias simuliris.simulang.proofmode.target_apply_core]
def targetApplyCore (lem : TSyntax `pmTerm) (onSuccess : IVarId → TacticM Unit)
    (onFailure : (Unit → TacticM Unit) → TacticM Unit) : TacticM Unit :=
  applyCore .target lem onSuccess onFailure

elab &"target_apply" colGt lem:pmTerm : tactic =>
  targetApplyCore lem (applyAndSimplify .target) (cannotApply lem)

elab &"target_smart_apply" colGt lem:pmTerm : tactic =>
  targetApplyCore lem (applyAndSimplify .target) (retryAfterStep .target lem)

@[rocq_alias simuliris.simulang.proofmode.source_apply_core]
def sourceApplyCore (lem : TSyntax `pmTerm) (onSuccess : IVarId → TacticM Unit)
    (onFailure : (Unit → TacticM Unit) → TacticM Unit) : TacticM Unit :=
  applyCore .source lem onSuccess onFailure

elab &"source_apply" colGt lem:pmTerm : tactic =>
  sourceApplyCore lem (applyAndSimplify .source) (cannotApply lem)

elab &"source_smart_apply" colGt lem:pmTerm : tactic =>
  sourceApplyCore lem (applyAndSimplify .source) (retryAfterStep .source lem)

@[rocq_alias simuliris.simulang.proofmode.sim_apply_core]
def simApplyCore (lem : TSyntax `pmTerm) (onSuccess : IVarId → TacticM Unit)
    (onFailure : (Unit → TacticM Unit) → TacticM Unit) : TacticM Unit :=
  applyCore .simExpr lem onSuccess onFailure

elab &"sim_apply" colGt lem:pmTerm : tactic =>
  simApplyCore lem (applyAndSimplify .simExpr) (cannotApply lem)

elab &"sim_smart_apply" colGt lem:pmTerm : tactic =>
  simApplyCore lem (applyAndSimplify .simExpr) (retryAfterStep .simExpr lem)

/-- Switch to the requested side, run its pure prelude, then choose the
first redex of the requested kind before looking up resources. -/
def redex (k : Judgment) (test : Q(SimpLang.Expr) → MetaM Bool) :
    TacticM (Q(SimpLang.Ectx) × Q(SimpLang.Expr)) := do
  selectSide k
  pures k
  let (e, _) ← redArgs (← expect k)
  let some r ← reshapeExpr (m := TacticM) e fun K t => do
    let t ← exposeStep t
    guard (← test t)
    return (K, t)
  | throwError "requested redex not found in {e}"
  return r

def call (k : Judgment) : TacticM Unit := withMainContext do
  let (K, _) ← redex k fun t => do
    let ~q(SimpLang.Expr.call (.val (.lit (.fn $_f))) (.val $_v)) := t | return false
    return true
  let rule := if k == .target then ``tac_target_red_call else ``tac_source_red_call
  applyRule rule [(`K, K)] [`hi]
  finishSide k

elab &"target_call" : tactic => call .target
elab &"source_call" : tactic => call .source

abbrev HypName := TSyntax ``binderIdent

def allocName (g : IrisGoal) (spec : Option HypName) (fallback : Name)
    (ty : Expr) : TacticM (Name × IVarId × Bool) := do
  let id ← mkFreshIVarId false
  let some spec := spec | return (← mkFreshUserName fallback, id, false)
  let (name, ref) ← getFreshName spec
  if (g.hyps.find? name).isSome then throwErrorAt spec "hypothesis {name} already exists"
  addHypInfo ref name id g.prop ty (isBinder := true)
  return (name, id, !ref.isIdent)

/-- The rule supplies the size first and the points-to predicate second.
Assign the requested names in the user's order, points-to then size. -/
def nameAllocation (g : IrisGoal) (loc : Lean.Ident) (points size : Option HypName) : TacticM Unit := do
  if (← getLCtx).findFromUserName? loc.getId |>.isSome then
    throwErrorAt loc "location name {loc} already exists"
  let (l, m) ← (← getMainGoal).intro loc.getId
  m.withContext do
    Term.addLocalVarInfo loc (mkFVar l)
    let some (_, _, Δ, goal) := parseEntails? (← instantiateMVars (← m.getType))
      | throwError "expected an allocation continuation"
    let cell := Δ.appArg!
    let block := Δ.appFn!.appArg!.appArg!
    let (pname, pid, dropP) ← allocName g points `Hloc cell
    let (sname, sid, dropS) ← allocName g size `Hsize block
    if pname == sname then throwError "points-to and size hypotheses must have distinct names"
    let hs := Hyps.mkSep g.hyps (.mkHyp g.bi sname sid q(false) block)
    let hyps := Hyps.mkSep hs (.mkHyp g.bi pname pid q(false) cell)
    let ty := IrisGoal.toExpr {g with e := _, hyps, goal}
    replaceMainGoal [← m.change ty]
    if dropP then evalTactic (← `(tactic| iclear $(mkIdent pname):ident))
    if dropS then evalTactic (← `(tactic| iclear $(mkIdent sname):ident))

def alloc (k : Judgment) (loc : Lean.Ident) (points size : Option HypName) :
    TacticM Unit := withMainContext do
  let (K, t) ← redex k fun e => do
    let ~q(SimpLang.Expr.allocN (.val (.lit (.int $_n))) (.val $_v)) := e | return false
    return true
  let ~q(SimpLang.Expr.allocN (.val (.lit (.int $n))) (.val $_v)) := t | failure
  let single ← isDefEq n q((1 : Int))
  let rule := if k == .target then
      if single then ``tac_target_red_alloc else ``tac_target_red_allocN
    else if single then ``tac_source_red_alloc else ``tac_source_red_allocN
  let g ← current
  focus do
    applyRule rule [(`K, K)]
    onContinuation do
      nameAllocation g loc points size
      finishSide k

elab &"target_alloc" loc:ident " as " p:binderIdent b:binderIdent : tactic => alloc .target loc p b
elab &"target_alloc" loc:ident : tactic => alloc .target loc none none

elab &"source_alloc" loc:ident " as " p:binderIdent b:binderIdent : tactic => alloc .source loc p b
elab &"source_alloc" loc:ident : tactic => alloc .source loc none none

def free (k : Judgment) : TacticM Unit := withMainContext do
  let (K, t) ← redex k fun e => do
    let ~q(SimpLang.Expr.freeN (.val (.lit (.int $_n))) (.val (.lit (.loc $_l)))) := e | return false
    return true
  let ~q(SimpLang.Expr.freeN (.val (.lit (.int $n))) _) := t | failure
  let scalar := if k == .target then ``tac_target_red_free else ``tac_source_red_free
  let vector := if k == .target then ``tac_target_red_freeN else ``tac_source_red_freeN
  focus do
    let one ← observing? do
      guard (← isDefEq n q((1 : Int)))
      applyRule scalar [(`K, K)] [`hi, `hj]
    if one.isNone then applyRule vector [(`K, K)] [`hi, `hj]
    onContinuation (finishSide k)

elab &"target_free" : tactic => free .target
elab &"source_free" : tactic => free .source

def load (k : Judgment) : TacticM Unit := withMainContext do
  let (K, t) ← redex k fun e => do
    let ~q(SimpLang.Expr.load $o (.val (.lit (.loc $_l)))) := e | return false
    isDefEq o q(SimpLang.Order.sc) <||> isDefEq o q(SimpLang.Order.na1)
  let ~q(SimpLang.Expr.load $o $_e) := t | failure
  let sc ← isDefEq o q(SimpLang.Order.sc)
  let rule := if k == .target then
      if sc then ``tac_target_red_loadsc else ``tac_target_red_loadna
    else if sc then ``tac_source_red_loadsc else ``tac_source_red_loadna
  applyRule rule [(`K, K)] [`hi]
  finishSide k

elab &"target_load" : tactic => load .target
elab &"source_load" : tactic => load .source

def store (k : Judgment) : TacticM Unit := withMainContext do
  let (K, _) ← redex k fun e => do
    let ~q(SimpLang.Expr.store $_o (.val (.lit (.loc $_l))) (.val $_v)) := e | return false
    return true
  let rule := if k == .target then ``tac_target_red_store else ``tac_source_red_store
  applyRule rule [(`K, K)] [`hi] true
  evalTactic (← `(tactic| first | left; rfl | right; rfl))
  finishSide k

elab &"target_store" : tactic => store .target
elab &"source_store" : tactic => store .source

@[rocq_alias simuliris.simulang.proofmode.source_stuck_sidecond]
def sourceStuckSidecond : TacticM Unit := focus do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [SimpLang.binOpEval, SimpLang.unOpEval, SimpLang.ValsCompareSafe, SimpLang.ValIsUnboxed,
      SimpLang.LitIsUnboxed] at *))
  evalTactic (← `(tactic| all_goals grind))

elab &"source_stuck_sidecond" : tactic => sourceStuckSidecond

@[rocq_alias simuliris.simulang.proofmode.source_stuck_sidecond_bt]
def sourceStuckSidecondBt : TacticM Unit := sourceStuckSidecond

elab &"source_stuck_sidecond_bt" : tactic => sourceStuckSidecondBt

@[rocq_alias simuliris.simulang.proofmode.discr_source]
def discrSource : TacticM Unit :=
  SimTactic.discrSource q(simpLang) toSim

elab &"discr_source" : tactic => focus discrSource

def reachFocus (pat : Syntax) (discard : Bool) : TacticM Unit :=
  SimTactic.reachFocus atFocus exprSimp (focusExpr pat) discard

elab &"safe_reach_bind" pat:term:max : tactic => reachFocus pat false
elab &"safe_reach_fill" pat:term:max : tactic => reachFocus pat true

end

theorem empty_union {t u : SimpLang.Expr}
    (ht : SimpLang.freeVars t = ∅) (hu : SimpLang.freeVars u = ∅) :
    simpLang.freeVars t ∪ simpLang.freeVars u = ∅ := by
  change SimpLang.freeVars t ∪ SimpLang.freeVars u = ∅
  rw [ht, hu]
  apply Iris.Std.LawfulSet.ext
  intro i
  rw [Iris.Std.LawfulSet.mem_union]
  rw [or_self]

meta section
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

/-- stdpp's remove_dups retains the last occurrence of each variable. -/
def freeNames (t u : Q(SimpLang.Expr)) : MetaM (List Expr) := do
  let wt ← W.ofExpr t
  let wu ← W.ofExpr u
  let mut xs : Q(List Simuliris.Ident) := q(W.freeVars $wt ++ W.freeVars $wu)
  let mut rev := []
  repeat
    let red : Q(List Simuliris.Ident) ← whnf xs
    if red.isAppOf ``List.nil then break
    unless red.isAppOf ``List.cons do
      throwError "could not compute free variables in {t} and {u}"
    rev := red.appFn!.appArg! :: rev
    xs := red.appArg!
  let mut out := []
  for x in rev do
    unless ← out.anyM (isDefEq x) do out := x :: out
  return out

@[rocq_alias simuliris.simulang.proofmode.log_rel_subst_l]
def logRelSubstL (xs : List Expr) (cont : TacticM Unit) : TacticM Unit := do
  match xs with
  | [] => cont
  | x :: l =>
    withMainContext do
      let g ← current
      let args := g.goal.getAppArgs
      let vr ← Term.exprToSyntax args[args.size - 4]!
      let name ← Term.exprToSyntax x
      evalTactic (← `(tactic| iapply genLogRel_subst (Λ := simpLang)
        $vr _ $name _ _ (SimpLang.Val.lit .unit) $$ []))
      focus do
        evalTactic (← `(tactic| (imodintro; first
          | itrivial
          | iassumption
          | ipureintro; rfl
          | exact BI.pure_intro (rfl : SimpLang.BaseLit.unit = .unit))))
        done
      let vt := mkIdent (← mkFreshUserName `vₜ)
      let vs := mkIdent (← mkFreshUserName `vₛ)
      let h := mkIdent (← mkFreshUserName `H)
      evalTactic (← `(tactic| iintro !> %$vt:ident %$vs:ident #$h:ident))
      evalTactic (← `(tactic| simp only [SimpLang.substMap_singleton]))
      logRelSubstL l do
        cont
        evalTactic (← `(tactic| irevert %$vt:ident %$vs:ident $h:ident))

@[rocq_alias simuliris.simulang.proofmode.log_rel]
def logRel : TacticM Unit := withMainContext do
  let g ← current
  let mut goal := g.goal
  while !goal.isAppOf ``genLogRel do
    let some e ← unfoldDefinition? goal | throwError "expected a logical relation"
    goal := e
  let args := goal.getAppArgs
  let t := args[args.size - 2]!
  let u := args[args.size - 1]!
  let t := (← unfoldDefinition? t).getD t
  let u := (← unfoldDefinition? u).getD u
  goal := mkApp2 goal.appFn!.appFn! t u
  replaceMainGoal [← (← getMainGoal).change (IrisGoal.toExpr {g with e := _, goal})]
  logRelSubstL (← freeNames t u) do
    simplSubst
    withMainContext do
      let g ← current
      let closed := fun (e : Q(SimpLang.Expr)) => do
        let h ← mkFreshExprSyntheticOpaqueMVar q(SimpLang.freeVars $e = ∅)
        let [] ← run h.mvarId! solveIsClosed | throwError "unresolved closure goal for {e}"
        Term.exprToSyntax (← instantiateMVars h)
      let ht ← closed g.goal.appFn!.appArg!
      let hu ← closed g.goal.appArg!
      evalTactic (← `(tactic| iapply (genLogRel_closed (Λ := simpLang) _ _ _ _
        (SimProof.empty_union $ht $hu)).mpr))

elab &"log_rel" : tactic => focus logRel

end
end Simuliris.SimuLang.SimProof
