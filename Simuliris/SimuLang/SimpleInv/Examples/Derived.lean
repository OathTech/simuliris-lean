/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/examples/derived.v at 669e5f6.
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
public import Simuliris.SimuLang.SimpleInv.Inv

/-! Derived Hoare triples and quadruples for the simple invariant. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv.Examples.Derived
open SimpLang Iris Iris.BI

section Derived
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.safe_div_int_nonzero]
theorem safe_div_int_nonzero (v₁ v₂ : Val) (p : SimpLang.Prog) (σ : State) :
    SafeImplies (Λ := simpLang) ((∃ n, v₁ = .lit (.int n)) ∧ (∃ n, v₂ = .lit (.int n) ∧ n ≠ 0))
      p (.binOp .quot (.val v₁) (.val v₂)) σ := by
  infer_instance

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_bind']
theorem sim_bind' (P : IProp GF) (eₜ eₛ : Expr) (Kₜ Kₛ : Ectx) (π : ThreadId)
    (Φ Φ' : Expr → Expr → IProp GF)
    (he : ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ' }}})
    (hk : ∀ t s, ⊢ {{{ Φ' t s }}} fill Kₜ t ⪯[π] (fill Kₛ s) {{{ Φ }}}) :
    ⊢ {{{ P }}} fill Kₜ eₜ ⪯[π] (fill Kₛ eₛ) {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> HP
  ihave Hs := he $$ HP
  iapply simExpr_bind (Λ := simpLang) Kₜ Kₛ eₜ eₛ Φ π
  iapply simExpr_wand (Λ := simpLang) _ _ _ _ π $$ Hs []
  iintro %t %s Hp
  iapply hk t s $$ Hp

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_bind]
theorem sim_bind (P : IProp GF) (eₜ eₛ : Expr) (Kₜ Kₛ : Ectx) (π : ThreadId)
    (Φ Φ' : Val → Val → IProp GF)
    (he : ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ liftPost (Λ := simpLang) Φ' }}})
    (hk : ∀ t s, ⊢ {{{ Φ' t s }}} fill Kₜ (.val t) ⪯[π] (fill Kₛ (.val s))
      {{{ liftPost (Λ := simpLang) Φ }}}) :
    ⊢ {{{ P }}} fill Kₜ eₜ ⪯[π] (fill Kₛ eₛ) {{{ liftPost (Λ := simpLang) Φ }}} := by
  unfold hoareSim at *
  iintro !> HP
  ihave Hs := he $$ HP
  iapply Simuliris.sim_bind (Λ := simpLang) eₜ eₛ Kₜ Kₛ _ π
  iapply sim_wand (Λ := simpLang) eₜ eₛ Φ' _ π $$ [Hs] []
  · to_sim
    iexact Hs
  iintro %t %s Hp
  rw [show Simuliris.ofVal (Λ := simpLang) t = Expr.val t from rfl,
    show Simuliris.ofVal (Λ := simpLang) s = Expr.val s from rfl]
  iapply hk t s $$ Hp

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_frame']
theorem sim_frame' (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) (R : IProp GF)
    (hs : ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ P ∗ R }}} eₜ ⪯[π] eₛ {{{ fun t s => iprop(Φ t s ∗ R) }}} := by
  unfold hoareSim at *
  iintro !> ⟨HP, HR⟩
  ihave Hs := hs $$ HP
  iapply simExpr_wand (Λ := simpLang) _ _ _ _ π $$ Hs [HR]
  iintro %t %s H
  iframe H HR

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_frame]
theorem sim_frame (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId)
    (Φ : Val → Val → IProp GF) (R : IProp GF)
    (hs : ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ liftPost (Λ := simpLang) Φ }}}) :
    ⊢ {{{ P ∗ R }}} eₜ ⪯[π] eₛ
      {{{ liftPost (Λ := simpLang) (fun t s => iprop(Φ t s ∗ R)) }}} := by
  unfold hoareSim at *
  iintro !> ⟨HP, HR⟩
  ihave Hs := hs $$ HP
  sim_finish
  iapply sim_wand (Λ := simpLang) eₜ eₛ Φ _ π $$ [Hs] [HR]
  · to_sim
    iexact Hs
  iintro %t %s H
  iframe H HR

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_base]
theorem sim_base (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (hp : ⊢ P -∗ Φ eₜ eₛ) : ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim
  iintro !> HP
  iapply simExpr_base (Λ := simpLang)
  iapply hp $$ HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_mono]
theorem sim_mono (P Q : IProp GF) (eₜ eₛ : Expr) (π : ThreadId)
    (Φ Φ' : Expr → Expr → IProp GF) (hpre : ⊢ P -∗ Q) (hpost : ∀ t s, ⊢ Φ' t s -∗ Φ t s)
    (hs : ⊢ {{{ Q }}} eₜ ⪯[π] eₛ {{{ Φ' }}}) :
    ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> HP
  iapply simExpr_wand (Λ := simpLang) _ _ Φ' Φ π $$ [HP] []
  · iapply hs
    iapply hpre $$ HP
  iintro %t %s H
  iapply hpost t s $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_src_safe]
theorem sim_src_safe (P : IProp GF) (Q : Prop) (eₜ eₛ : Expr) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) (hsafe : ∀ p σ, SafeImplies (Λ := simpLang) Q p eₛ σ)
    (hs : ⊢ {{{ P ∗ ⌜Q⌝ }}} eₜ ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> HP
  iapply sim_safe_implies (Λ := simpLang) Q eₛ eₜ Φ π hsafe
  iintro HQ
  iapply hs
  iframe HP HQ

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_paco]
theorem sim_paco (I : IProp GF) (eₜ eₛ eₜ' eₛ' : Expr) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) (ht : PureExec (Λ := simpLang) True 1 eₜ eₜ')
    (hs : PureExec (Λ := simpLang) True 1 eₛ eₛ')
    (h : ⊢ {{{ I }}} eₜ' ⪯[π] eₛ'
      {{{ fun t s => iprop(Φ t s ∨ (⌜t = eₜ⌝ ∗ ⌜s = eₛ⌝ ∗ I)) }}}) :
    ⊢ {{{ I }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> HI
  iapply sim_lift_coind_pure (Λ := simpLang) I eₜ eₜ' eₛ eₛ' Φ π True True
    (ht := ht) (hs := hs) trivial trivial $$ [] HI
  iintro !> HI
  iapply h $$ HI

/-! Source triples. -/

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_sim]
theorem source_sim (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId)
    (Ψ : Expr → IProp GF) (Φ : Expr → Expr → IProp GF)
    (hr : ⊢ [{{ P }}] eₛ @ π [{{ Ψ }}]s)
    (hs : ∀ u, ⊢ {{{ Ψ u }}} eₜ ⪯[π] u {{{ Φ }}}) :
    ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at hs ⊢
  unfold hoareSrc at hr
  iintro !> HP
  to_source
  iapply sourceRed_wand (Λ := simpLang) Ψ _ π eₛ $$ [HP] []
  · iapply hr $$ HP
  iintro %u H
  iapply hs u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_base]
theorem source_base (P : IProp GF) (eₛ : Expr) (π : ThreadId) (Ψ : Expr → IProp GF)
    (hs : ⊢ P -∗ Ψ eₛ) : ⊢ [{{ P }}] eₛ @ π [{{ Ψ }}]s := by
  unfold hoareSrc
  iintro !> HP
  iapply sourceRed_base (Λ := simpLang)
  imodintro
  iapply hs $$ HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_bind]
theorem source_bind (P : IProp GF) (Kₛ : Ectx) (eₛ : Expr) (π : ThreadId)
    (Ψ Ψ' : Expr → IProp GF)
    (he : ⊢ [{{ P }}] eₛ @ π [{{ Ψ' }}]s)
    (hk : ∀ u, ⊢ [{{ Ψ' u }}] (fill Kₛ u) @ π [{{ Ψ }}]s) :
    ⊢ [{{ P }}] (fill Kₛ eₛ) @ π [{{ Ψ }}]s := by
  unfold hoareSrc at *
  iintro !> HP
  iapply sourceRed_bind (Λ := simpLang) eₛ Kₛ π _
  iapply sourceRed_wand (Λ := simpLang) Ψ' _ π eₛ $$ [HP] []
  · iapply he $$ HP
  iintro %u H
  iapply hk u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_focus]
theorem source_focus (P : IProp GF) (eₜ eₛ : Expr) (Kₛ : Ectx) (π : ThreadId)
    (Ψ : Expr → IProp GF) (Φ : Expr → Expr → IProp GF)
    (hr : ⊢ [{{ P }}] eₛ @ π [{{ Ψ }}]s)
    (hs : ∀ u, ⊢ {{{ Ψ u }}} eₜ ⪯[π] (fill Kₛ u) {{{ Φ }}}) :
    ⊢ {{{ P }}} eₜ ⪯[π] (fill Kₛ eₛ) {{{ Φ }}} := by
  unfold hoareSim at hs ⊢
  unfold hoareSrc at hr
  iintro !> HP
  to_source
  iapply sourceRed_bind (Λ := simpLang) eₛ Kₛ π _
  iapply sourceRed_wand (Λ := simpLang) Ψ _ π eₛ $$ [HP] []
  · iapply hr $$ HP
  iintro %u H
  to_sim
  iapply hs u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_frame]
theorem source_frame (P R : IProp GF) (eₛ : Expr) (π : ThreadId) (Ψ : Expr → IProp GF)
    (hs : ⊢ [{{ P }}] eₛ @ π [{{ Ψ }}]s) :
    ⊢ [{{ P ∗ R }}] eₛ @ π [{{ fun u => iprop(Ψ u ∗ R) }}]s := by
  unfold hoareSrc at *
  iintro !> ⟨HP, HR⟩
  iapply sourceRed_wand (Λ := simpLang) Ψ _ π eₛ $$ [HP] [HR]
  · iapply hs $$ HP
  iintro %u H
  iframe H HR

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_pure]
theorem source_pure (P : IProp GF) (eₛ eₛ' : Expr) (n : Nat) (π : ThreadId)
    (Ψ : Expr → IProp GF) (hp : PureExec (Λ := simpLang) True n eₛ eₛ')
    (hs : ⊢ [{{ P }}] eₛ' @ π [{{ Ψ }}]s) : ⊢ [{{ P }}] eₛ @ π [{{ Ψ }}]s := by
  unfold hoareSrc at *
  iintro !> HP
  iapply sourceRed_lift_pure (Λ := simpLang) π Ψ n eₛ eₛ' True hp trivial
  iapply hs $$ HP

/-! Target triples. -/

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_sim]
theorem target_sim (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId)
    (Ψ : Expr → IProp GF) (Φ : Expr → Expr → IProp GF)
    (hr : ⊢ [{{ P }}] eₜ [{{ Ψ }}]t)
    (hs : ∀ u, ⊢ {{{ Ψ u }}} u ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at hs ⊢
  unfold hoareTgt at hr
  iintro !> HP
  to_target
  iapply targetRed_wand (Λ := simpLang) Ψ _ eₜ $$ [HP] []
  · iapply hr $$ HP
  iintro %u H
  iapply hs u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_base]
theorem target_base (P : IProp GF) (eₜ : Expr) (Ψ : Expr → IProp GF)
    (hs : ⊢ P -∗ Ψ eₜ) : ⊢ [{{ P }}] eₜ [{{ Ψ }}]t := by
  unfold hoareTgt
  iintro !> HP
  iapply targetRed_base (Λ := simpLang)
  imodintro
  iapply hs $$ HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_bind]
theorem target_bind (P : IProp GF) (Kₜ : Ectx) (eₜ : Expr) (_π : ThreadId)
    (Ψ Ψ' : Expr → IProp GF)
    (he : ⊢ [{{ P }}] eₜ [{{ Ψ' }}]t)
    (hk : ∀ u, ⊢ [{{ Ψ' u }}] (fill Kₜ u) [{{ Ψ }}]t) :
    ⊢ [{{ P }}] (fill Kₜ eₜ) [{{ Ψ }}]t := by
  unfold hoareTgt at *
  iintro !> HP
  iapply targetRed_bind (Λ := simpLang) eₜ Kₜ _
  iapply targetRed_wand (Λ := simpLang) Ψ' _ eₜ $$ [HP] []
  · iapply he $$ HP
  iintro %u H
  iapply hk u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_focus]
theorem target_focus (P : IProp GF) (eₜ eₛ : Expr) (Kₜ : Ectx) (π : ThreadId)
    (Ψ : Expr → IProp GF) (Φ : Expr → Expr → IProp GF)
    (hr : ⊢ [{{ P }}] eₜ [{{ Ψ }}]t)
    (hs : ∀ u, ⊢ {{{ Ψ u }}} fill Kₜ u ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ P }}} fill Kₜ eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at hs ⊢
  unfold hoareTgt at hr
  iintro !> HP
  to_target
  iapply targetRed_bind (Λ := simpLang) eₜ Kₜ _
  iapply targetRed_wand (Λ := simpLang) Ψ _ eₜ $$ [HP] []
  · iapply hr $$ HP
  iintro %u H
  to_sim
  iapply hs u $$ H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_frame]
theorem target_frame (P R : IProp GF) (eₜ : Expr) (_π : ThreadId) (Ψ : Expr → IProp GF)
    (hs : ⊢ [{{ P }}] eₜ [{{ Ψ }}]t) :
    ⊢ [{{ P ∗ R }}] eₜ [{{ fun u => iprop(Ψ u ∗ R) }}]t := by
  unfold hoareTgt at *
  iintro !> ⟨HP, HR⟩
  iapply targetRed_wand (Λ := simpLang) Ψ _ eₜ $$ [HP] [HR]
  · iapply hs $$ HP
  iintro %u H
  iframe H HR

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_pure]
theorem target_pure (P : IProp GF) (eₜ eₜ' : Expr) (n : Nat) (_π : ThreadId)
    (Ψ : Expr → IProp GF) (hp : PureExec (Λ := simpLang) True n eₜ eₜ')
    (hs : ⊢ [{{ P }}] eₜ' [{{ Ψ }}]t) : ⊢ [{{ P }}] eₜ [{{ Ψ }}]t := by
  unfold hoareTgt at *
  iintro !> HP
  iapply targetRed_lift_pure (Λ := simpLang) Ψ n eₜ eₜ' True hp trivial
  iapply hs $$ HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_load]
theorem source_load (l : Loc) (q : Qp) (v : Val) (_P : IProp GF) (o : Order) (π : ThreadId)
    (ho : o = .sc ∨ o = .na1) :
    ⊢ [{{ l ↦s{q} v }}] (.load o sl(#l)) @ π
      [{{ fun u => iprop(⌜u = Expr.val v⌝ ∗ l ↦s{q} v) }}]s := by
  unfold hoareSrc
  iintro !> H
  iapply sourceRed_load π o l q v _ ho $$ H
  iintro Hl
  source_finish
  imodintro
  iframe Hl
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_store]
theorem source_store (l : Loc) (v v' : Val) (o : Order) (_P : IProp GF) (π : ThreadId)
    (ho : o = .sc ∨ o = .na1) :
    ⊢ [{{ l ↦s v' }}] (.store o sl(#l) (.val v)) @ π
      [{{ fun u => iprop(⌜u = sl(#())⌝ ∗ l ↦s v) }}]s := by
  unfold hoareSrc
  iintro !> Hs
  iapply sourceRed_store π l v v' o _ ho $$ Hs
  iintro Hl
  source_finish
  imodintro
  iframe Hl
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_alloc]
theorem source_alloc (v : Val) (n : Int) (π : ThreadId) (hn : n > 0) :
    ⊢ [{{ True }}] (.allocN sl(#n) (.val v)) @ π
      [{{ fun u => iprop(∃ l : Loc, ⌜u = sl(#l)⌝ ∗ l ↦s∗ List.replicate n.toNat v ∗
        † l …s n.toNat) }}]s := by
  unfold hoareSrc
  iintro !> -
  source_alloc l as Hl Hf
  · exact hn
  imodintro
  iexists l
  iframe Hl Hf
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_freeN]
theorem source_freeN (vs : List Val) (n : Nat) (l : Loc) (π : ThreadId) (hn : vs.length = n) :
    ⊢ [{{ l ↦s∗ vs ∗ † l …s (n : Int).toNat }}] (.freeN sl(#(n : Int)) sl(#l)) @ π
      [{{ fun u => iprop(⌜u = sl(#())⌝) }}]s := by
  unfold hoareSrc
  iintro !> ⟨Hs, Hf⟩
  source_free
  · omega
  imodintro
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.source_call]
theorem source_call (f : FName) (x : Ident) (e : Expr) (v : Val) (P : IProp GF) (π : ThreadId)
    (Ψ : Expr → IProp GF)
    (hs : ⊢ [{{ f @ₛ (x, e) ∗ P }}] (applyFunc (x, e) v) @ π [{{ Ψ }}]s) :
    ⊢ [{{ f @ₛ (x, e) ∗ P }}] (.call sl(f#f) (.val v)) @ π [{{ Ψ }}]s := by
  unfold hoareSrc at *
  iintro !> ⟨#Hc, HP⟩
  iapply sourceRed_call π f (x, e) v _ $$ Hc
  iapply hs
  iframe HP Hc

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_load]
theorem target_load (l : Loc) (q : Qp) (v : Val) (_P : IProp GF) (o : Order)
    (ho : o = .sc ∨ o = .na1) :
    ⊢ [{{ l ↦t{q} v }}] (.load o sl(#l))
      [{{ fun u => iprop(⌜u = Expr.val v⌝ ∗ l ↦t{q} v) }}]t := by
  unfold hoareTgt
  iintro !> H
  iapply targetRed_load o l q v _ ho $$ H
  iintro Hl
  target_finish
  imodintro
  iframe Hl
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_store]
theorem target_store (l : Loc) (v v' : Val) (_P : IProp GF) (o : Order) (_π : ThreadId)
    (_ho : o = .sc ∨ o = .na1) :
    ⊢ [{{ l ↦t v' }}] (.store .sc sl(#l) (.val v))
      [{{ fun u => iprop(⌜u = sl(#())⌝ ∗ l ↦t v) }}]t := by
  unfold hoareTgt
  iintro !> Hs
  iapply targetRed_store l v v' .sc _ (.inl rfl) $$ Hs
  iintro Hl
  target_finish
  imodintro
  iframe Hl
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_alloc]
theorem target_alloc (v : Val) (n : Int) (hn : n > 0) :
    ⊢ [{{ True }}] (.allocN sl(#n) (.val v))
      [{{ fun u => iprop(∃ l : Loc, ⌜u = sl(#l)⌝ ∗ l ↦t∗ List.replicate n.toNat v ∗
        † l …t n.toNat) }}]t := by
  unfold hoareTgt
  iintro !> -
  target_alloc l as Hl Hf
  · exact hn
  imodintro
  iexists l
  iframe Hl Hf
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_free]
theorem target_free (vs : List Val) (n : Nat) (l : Loc) (hn : vs.length = n) :
    ⊢ [{{ l ↦t∗ vs ∗ † l …t (n : Int).toNat }}] (.freeN sl(#(n : Int)) sl(#l))
      [{{ fun u => iprop(⌜u = sl(#())⌝) }}]t := by
  unfold hoareTgt
  iintro !> ⟨Hs, Hf⟩
  target_free
  · omega
  imodintro
  ipureintro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.target_call]
theorem target_call (f : FName) (x : Ident) (e : Expr) (v : Val) (P : IProp GF)
    (Ψ : Expr → IProp GF)
    (hs : ⊢ [{{ f @ₜ (x, e) ∗ P }}] (applyFunc (x, e) v) [{{ Ψ }}]t) :
    ⊢ [{{ f @ₜ (x, e) ∗ P }}] (.call sl(f#f) (.val v)) [{{ Ψ }}]t := by
  unfold hoareTgt at *
  iintro !> ⟨#Hc, HP⟩
  iapply targetRed_call f (x, e) v _ $$ Hc
  iapply hs
  iframe HP Hc

/-! Quadruples. -/

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_while]
theorem sim_while (I : IProp GF) (cₜ cₛ bₜ bₛ : Expr) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) :
    let wₜ := Expr.while_ cₜ bₜ
    let wₛ := Expr.while_ cₛ bₛ
    (⊢ {{{ I }}} (.ite cₜ (bₜ ;; wₜ) sl(#())) ⪯[π] (.ite cₛ (bₛ ;; wₛ) sl(#()))
        {{{ fun t s => iprop(Φ t s ∨ (⌜t = wₜ⌝ ∗ ⌜s = wₛ⌝ ∗ I)) }}}) →
    ⊢ {{{ I }}} wₜ ⪯[π] wₛ {{{ Φ }}} := by
  intro wₜ wₛ hs
  exact sim_paco I wₜ wₛ _ _ π Φ (pure_while cₜ bₜ) (pure_while cₛ bₛ) hs

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_while_simple]
theorem sim_while_simple (I : IProp GF) (cₜ cₛ bₜ bₛ : Expr) (π : ThreadId)
    (Q : IProp GF) (_Φ : Expr → Expr → IProp GF)
    (hc : ⊢ {{{ I }}} cₜ ⪯[π] cₛ
      {{{ liftPost (Λ := simpLang) (fun t s =>
        iprop(val_rel t s ∗ ((⌜s = sv(#true)⌝ ∗ I) ∨ (⌜s ≠ sv(#true)⌝ ∗ Q)))) }}})
    (hb : ⊢ {{{ I }}} bₜ ⪯[π] bₛ {{{ liftPost (Λ := simpLang) (fun _ _ => I) }}}) :
    ⊢ {{{ I }}} (.while_ cₜ bₜ) ⪯[π] (.while_ cₛ bₛ)
      {{{ liftPost (Λ := simpLang) (fun _ _ => Q) }}} := by
  apply sim_while
  unfold hoareSim at *
  iintro !> HI
  sim_bind cₜ cₛ
  iapply sim_wand (Λ := simpLang) _ _ (fun t s =>
    iprop(val_rel t s ∗ ((⌜s = sv(#true)⌝ ∗ I) ∨ (⌜s ≠ sv(#true)⌝ ∗ Q)))) _ π $$ [HI] []
  · to_sim
    iapply hc $$ HI
  iintro %vₜ %vₛ Hc
  discr_source
  rename_i b
  icases Hc with ⟨Hv, ⟨%he, HI⟩ | ⟨%he, HQ⟩⟩
  · have heq := BaseLit.bool.inj (Val.lit.inj he)
    subst b
    val_discr_source Hv
    sim_pures
    sim_bind bₜ bₛ
    iapply sim_wand (Λ := simpLang) _ _ (fun _ _ => I) _ π $$ [HI] []
    · to_sim
      iapply hb $$ HI
    iintro %t %s HI
    sim_pures
    iapply simExpr_base (Λ := simpLang)
    iright
    iframe HI
    isplitr <;> ipureintro <;> rfl
  · val_discr_source Hv
    cases b with
    | true => exact False.elim (he rfl)
    | false =>
      sim_pures
      iapply simExpr_base (Λ := simpLang)
      ileft
      rw [show sl(#()) = Simuliris.ofVal (Λ := simpLang) sv(#()) from rfl]
      iapply liftPost_val (Λ := simpLang) _ sv(#()) sv(#())
      iexact HQ

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_global_var]
theorem sim_global_var (A : Ident) (π : ThreadId) :
    ⊢ {{{ True }}} (.globalVar A) ⪯[π] (.globalVar A)
      {{{ liftPost (Λ := simpLang) (fun t s =>
        iprop(∃ lₜ lₛ : Loc, ⌜t = sv(#lₜ)⌝ ∗ ⌜s = sv(#lₛ)⌝ ∗ lₜ ↔h lₛ)) }}} := by
  unfold hoareSim
  iintro !> -
  iapply SimuLang.sim_global_var locRel A π _ sim_bij_contains_globalbij
  iintro %t %s Hb
  rw [show Expr.val sv(#t) = Simuliris.ofVal (Λ := simpLang) sv(#t) from rfl,
    show Expr.val sv(#s) = Simuliris.ofVal (Λ := simpLang) sv(#s) from rfl]
  iapply liftPost_val (Λ := simpLang) _ sv(#t) sv(#s)
  iexists t, s
  iframe Hb
  isplitr <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_insert_bijN]
theorem sim_insert_bijN (lₜ lₛ : Loc) (vsₜ vsₛ : List Val) (n : Nat) (eₜ eₛ : Expr)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) (P : IProp GF)
    (hn : n > 0) (ht : vsₜ.length = n) (hs : vsₛ.length = n)
    (h : ⊢ {{{ lₜ ↔h lₛ ∗ P }}} eₜ ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ lₜ ↦t∗ vsₜ ∗ lₛ ↦s∗ vsₛ ∗ ([∗list] _i ↦ t;s ∈ vsₜ;vsₛ, val_rel t s) ∗
          † lₛ …s n ∗ † lₜ …t n ∗ P }}} eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> ⟨Ht, Hs, Hv, Hfs, Hft, HP⟩
  iapply sim_bij_insertN π lₜ lₛ vsₜ vsₛ eₜ eₛ n Φ hn ht hs $$ Hft Hfs Ht Hs Hv
  iintro Hl
  iapply h
  iframe Hl HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_insert_bij]
theorem sim_insert_bij (lₜ lₛ : Loc) (vₜ vₛ : Val) (eₜ eₛ : Expr)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) (P : IProp GF)
    (h : ⊢ {{{ lₜ ↔h lₛ ∗ P }}} eₜ ⪯[π] eₛ {{{ Φ }}}) :
    ⊢ {{{ lₜ ↦t vₜ ∗ lₛ ↦s vₛ ∗ val_rel vₜ vₛ ∗ † lₛ …s 1 ∗ † lₜ …t 1 ∗ P }}}
      eₜ ⪯[π] eₛ {{{ Φ }}} := by
  unfold hoareSim at *
  iintro !> ⟨Ht, Hs, Hv, Hfs, Hft, HP⟩
  iapply sim_bij_insert π lₜ lₛ vₜ vₛ eₜ eₛ Φ $$ Hft Hfs Ht Hs Hv
  iintro Hl
  iapply h
  iframe Hl HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_fork]
theorem sim_fork (eₜ eₛ : Expr) (P : IProp GF) (π : ThreadId) (_Φ : Expr → Expr → IProp GF)
    (hf : ∀ π', ⊢ {{{ P }}} eₜ ⪯[π'] eₛ {{{ liftPost (Λ := simpLang) val_rel }}}) :
    ⊢ {{{ P }}} (.fork eₜ) ⪯[π] (.fork eₛ)
      {{{ liftPost (Λ := simpLang) (fun _ _ => iprop(True)) }}} := by
  unfold hoareSim at *
  iintro !> HP
  iapply SimuLang.sim_fork π eₜ eₛ _ $$ [] [HP]
  · sim_val
    imodintro
    itrivial
  iintro %π'
  dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
  iapply hf π' $$ HP

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_call]
theorem sim_call (f : FName) (vₜ vₛ : Val) (_P : IProp GF) (π : ThreadId)
    (_Φ : Expr → Expr → IProp GF) :
    ⊢ {{{ val_rel vₜ vₛ }}} (.call sl(f#f) (.val vₜ)) ⪯[π] (.call sl(f#f) (.val vₛ))
      {{{ liftPost (Λ := simpLang) val_rel }}} := by
  unfold hoareSim
  iintro !> #Hv
  iapply SimuLang.sim_call π _ _ vₜ vₛ f _ rfl rfl
  · dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
    iexact Hv
  iintro %u %v H
  rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
    show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
  iapply liftPost_val (Λ := simpLang) _ u v
  dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
  iexact H

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_load_public]
theorem sim_load_public (lₜ lₛ : Loc) (o : Order) (π : ThreadId) :
    ⊢ {{{ lₜ ↔h lₛ }}} (.load o sl(#lₜ)) ⪯[π] (.load o sl(#lₛ))
      {{{ liftPost (Λ := simpLang) val_rel }}} := by
  unfold hoareSim
  iintro !> Hb
  iapply sim_bij_load π lₜ lₛ o _ $$ Hb
  iintro %vt %vs Hv
  sim_finish
  rw [show Expr.val vt = Simuliris.ofVal (Λ := simpLang) vt from rfl,
    show Expr.val vs = Simuliris.ofVal (Λ := simpLang) vs from rfl]
  iapply sim_value (Λ := simpLang) _ π vt vs
  iexact Hv

-- The repeated target equality is the postcondition at the pin.
@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_store_public]
theorem sim_store_public (lₜ lₛ : Loc) (vₜ vₛ : Val) (o : Order) (π : ThreadId) :
    ⊢ {{{ lₜ ↔h lₛ ∗ val_rel vₜ vₛ }}}
      (.store o sl(#lₜ) (.val vₜ)) ⪯[π] (.store o sl(#lₛ) (.val vₛ))
      {{{ liftPost (Λ := simpLang) (fun t _ => iprop(⌜t = sv(#())⌝ ∗ ⌜t = sv(#())⌝)) }}} := by
  unfold hoareSim
  iintro !> ⟨Hb, Hv⟩
  iapply sim_bij_store π lₜ lₛ vₜ vₛ o _ $$ Hb Hv
  sim_val
  imodintro
  isplitr <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.derived.sim_free_public]
theorem sim_free_public (lₜ lₛ : Loc) (n : Int) (π : ThreadId) :
    ⊢ {{{ lₜ ↔h lₛ }}} (.freeN sl(#n) sl(#lₜ)) ⪯[π] (.freeN sl(#n) sl(#lₛ))
      {{{ liftPost (Λ := simpLang) (fun t _ => iprop(⌜t = sv(#())⌝ ∗ ⌜t = sv(#())⌝)) }}} := by
  unfold hoareSim
  iintro !> Hb
  iapply sim_bij_free π lₜ lₛ _ n $$ Hb
  sim_val
  imodintro
  isplitr <;> ipureintro <;> rfl

end Derived
end Simuliris.SimuLang.SimpleInv.Examples.Derived
