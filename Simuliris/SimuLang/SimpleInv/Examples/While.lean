/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/simple_inv/examples/while.v at 669e5f6.
-/
module

public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.ClassInstances
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.SimpleInv.Inv

/-! Loops, unbounded stuttering and coinductive simulations with recursion. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpleInv.Examples.While
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)
local notation "simV" => sim (Λ := simpLang)

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop_test]
def loop_test (n : BaseLit) : Expr :=
  sl(let: n := ref #n in while: #0 < !n do n <- !n - #1 od)

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop]
theorem loop (n : Nat) (π : ThreadId) :
    ⊢ simV val_rel π (loop_test (.int n)) sl(#()) := by
  unfold loop_test
  istart
  target_alloc l as Hl Hf
  sim_pures
  iclear Hf
  irevert Hl
  iinduction n with
  | zero =>
    iintro Hl
    target_while
    target_load
    sim_pures
    rw [decide_eq_false (show ¬ (0 : Int) < ((0 : Nat) : Int) by decide)]
    sim_pures
    sim_val
    imodintro
    apply pure_intro
    rfl
  | succ n ih =>
    iintro Hl
    target_while
    target_load
    sim_pures
    rw [decide_eq_true (show (0 : Int) < (n.succ : Int) by omega)]
    sim_pures
    target_load
    target_store
    sim_pures
    rw [show (n.succ : Int) - 1 = n by omega]
    iapply ih $$ Hl

@[rocq_alias simuliris.simulang.simple_inv.examples.while.mul_loop]
def mul_loop (e₁ e₂ : Expr) : Expr :=
  sl(let: m := &e₂ in
     let: n := ref &e₁ in
     let: acc := ref #0 in
     while: #0 < !n do acc <- !acc + m ;; n <- !n - #1 od ;;
     let: mv := !acc in
     &(Free(sl(n))) ;; &(Free(sl(acc))) ;; mv)

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop_lem]
theorem loop_lem (n₀ n m : Nat) (la ln : Loc) :
    ⊢ ln ↦t sv(#(n : Int)) -∗ la ↦t sv(#(((n₀ : Int) - (n : Int)) * (m : Int))) -∗
      targetRed (Λ := simpLang)
        sl(while: #0 < !#ln do #la <- !#la + #(m : Int) ;; #ln <- !#ln - #1 od)
        (fun u => iprop(⌜u = sl(#())⌝ ∗ ln ↦t sv(#0) ∗ la ↦t sv(#((n₀ : Int) * (m : Int))))) := by
  iintro Hn Hm
  irevert Hn Hm
  iinduction n with
  | zero =>
    iintro Hn Hm
    target_while
    sim_pures
    target_load
    sim_pures
    rw [decide_eq_false (show ¬ (0 : Int) < ((0 : Nat) : Int) by decide)]
    sim_pures
    rw [show (n₀ : Int) - ((0 : Nat) : Int) = n₀ by omega]
    imodintro
    iframe Hn Hm
    ipureintro
    rfl
  | succ n ih =>
    iintro Hn Hm
    target_while
    target_load
    sim_pures
    rw [decide_eq_true (show (0 : Int) < (n.succ : Int) by omega)]
    sim_pures
    target_load
    target_store
    target_load
    target_store
    sim_pures
    iapply ih $$ [Hn] [Hm]
    · rw [show (n.succ : Int) - 1 = n by omega]
      iexact Hn
    have h : ((n₀ : Int) - (n.succ : Int)) * (m : Int) + (m : Int) =
        ((n₀ : Int) - (n : Int)) * (m : Int) := by
      rw [show (n₀ : Int) - (n : Int) = (n₀ : Int) - (n.succ : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
    rw [h]
    iexact Hm

@[rocq_alias simuliris.simulang.simple_inv.examples.while.mul_sim]
theorem mul_sim (n m : Nat) (π : ThreadId) :
    ⊢ simV val_rel π (mul_loop sl(#(n : Int)) sl(#(m : Int))) sl(#(n : Int) * #(m : Int)) := by
  unfold mul_loop
  istart
  sim_pures
  target_alloc ln as Hn Hfn
  target_alloc la as Ha Hfa
  sim_pures
  target_bind (.while_ _ _)
  iapply targetRed_wand (Λ := simpLang)
    (fun u => iprop(⌜u = sl(#())⌝ ∗ ln ↦t sv(#0) ∗ la ↦t sv(#((n : Int) * (m : Int))))) _ _ $$ [Hn Ha]
  · iapply loop_lem n n m la ln $$ Hn [Ha]
    rw [Int.sub_self, Int.zero_mul]
    iexact Ha
  iintro %u ⟨%rfl, Hn, Ha⟩
  sim_pures
  target_load
  sim_pures
  target_free
  target_free
  sim_pures
  sim_val
  imodintro
  apply pure_intro
  rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop_lem']
theorem loop_lem' (n₀ n m : Nat) (la ln : Loc) (π : ThreadId) :
    ⊢ ln ↦s sv(#(n : Int)) -∗ la ↦s sv(#(((n₀ : Int) - (n : Int)) * (m : Int))) -∗
      sourceRed (Λ := simpLang)
        sl(while: #0 < !#ln do #la <- !#la + #(m : Int) ;; #ln <- !#ln - #1 od) π
        (fun u => iprop(⌜u = sl(#())⌝ ∗ ln ↦s sv(#0) ∗ la ↦s sv(#((n₀ : Int) * (m : Int))))) := by
  iintro Hn Hm
  irevert Hn Hm
  iinduction n with
  | zero =>
    iintro Hn Hm
    source_while
    sim_pures
    source_load
    sim_pures
    rw [decide_eq_false (show ¬ (0 : Int) < ((0 : Nat) : Int) by decide)]
    sim_pures
    rw [show (n₀ : Int) - ((0 : Nat) : Int) = n₀ by omega]
    imodintro
    iframe Hn Hm
    ipureintro
    rfl
  | succ n ih =>
    iintro Hn Hm
    source_while
    source_load
    sim_pures
    rw [decide_eq_true (show (0 : Int) < (n.succ : Int) by omega)]
    sim_pures
    source_load
    source_store
    source_load
    source_store
    sim_pures
    iapply ih $$ [Hn] [Hm]
    · rw [show (n.succ : Int) - 1 = n by omega]
      iexact Hn
    have h : ((n₀ : Int) - (n.succ : Int)) * (m : Int) + (m : Int) =
        ((n₀ : Int) - (n : Int)) * (m : Int) := by
      rw [show (n₀ : Int) - (n : Int) = (n₀ : Int) - (n.succ : Int) + 1 by omega,
        Int.add_mul, Int.one_mul]
    rw [h]
    iexact Hm

@[rocq_alias simuliris.simulang.simple_inv.examples.while.mul_sim']
theorem mul_sim' (n m : Nat) (π : ThreadId) :
    ⊢ simV val_rel π sl(#((n : Int) * (m : Int))) (mul_loop sl(#(n : Int)) sl(#(m : Int))) := by
  unfold mul_loop
  istart
  sim_pures
  source_alloc ln as Hn Hfn
  source_alloc la as Ha Hfa
  sim_pures
  source_bind (.while_ _ _)
  iapply sourceRed_wand (Λ := simpLang)
    (fun u => iprop(⌜u = sl(#())⌝ ∗ ln ↦s sv(#0) ∗ la ↦s sv(#((n : Int) * (m : Int))))) _ π _ $$ [Hn Ha]
  · iapply loop_lem' n n m la ln π $$ Hn [Ha]
    rw [Int.sub_self, Int.zero_mul]
    iexact Ha
  iintro %u ⟨%rfl, Hn, Ha⟩
  sim_pures
  source_load
  sim_pures
  source_free
  source_free
  sim_pures
  sim_val
  imodintro
  apply pure_intro
  rfl

-- This file's local discrimination tactic exposes the source reduction.
open Lean Meta Elab Tactic Qq in
@[rocq_alias simuliris.simulang.simple_inv.examples.while.discr_source]
private meta def discrSource : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| to_source))
  let g ← SimProof.expect .source
  let e : Q(SimpLang.Expr) := g.goal.getAppArgs[6]!
  let φ ← mkFreshExprMVarQ q(Prop)
  let (hs, pending) ← ProofMode.synthInstance q(∀ P σ, SafeImplies (Λ := simpLang) $φ P $e σ)
  unless pending.isEmpty do throwError "unresolved safety premises for {e}"
  let fact ← Term.exprToSyntax (← instantiateMVars φ)
  let proof ← Term.exprToSyntax (← instantiateMVars hs)
  evalTactic (← `(tactic| iapply sourceRed_safe_implies (Λ := simpLang) $fact _ _ _ $proof))

local elab "while_discr_source" : tactic => discrSource

@[rocq_alias simuliris.simulang.simple_inv.examples.while.input_loop]
def input_loop : Expr :=
  sl(let: cont := ref #true in
     while: !cont do cont <- &(.call sl(f#"external") sl(#())) od)

@[rocq_alias simuliris.simulang.simple_inv.examples.while.input_rec]
def input_rec : Func :=
  sl(λ: cont,
     if: cont then
       let: cont := &(.call sl(f#"external") sl(#())) in &(.call sl(f#"rec") sl(cont))
     else #())

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop_rec]
theorem loop_rec :
    ⊢ Ident.ofString "rec" @ₛ input_rec -∗
      log_rel input_loop (.call sl(f#"rec") sl(#true)) := by
  iintro #Hrec
  log_rel
  iintro !> %π -
  target_alloc l as Hl Hf
  sim_pures
  to_sim
  iapply sim_while_rec
    (fun vs => iprop(∃ vt, val_rel vt vs ∗ l ↦t vt)) input_rec _ (Ident.ofString "rec") π
    $$ [Hl] Hrec
  · iexists sv(#true)
    iframe Hl
    apply pure_intro
    rfl
  iintro !> %vs ⟨%vt, Hv, Hl⟩
  unfold applyFunc input_rec
  simpl_subst
  sim_pures
  while_discr_source
  iintro %hb
  obtain ⟨b, rfl⟩ := hb
  icases genValRel_litbool_source $$ Hv with %rfl
  sim_pures
  target_load
  cases b <;> sim_pures
  case true =>
    sim_bind (.call _ _) (.call _ _)
    to_sim
    iapply sim_call π _ _ _ _ _ _ rfl rfl
    · apply pure_intro
      rfl
    iintro %u %v H
    rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
      show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
    iapply liftPost_val (Λ := simpLang) _ u v
    target_store
    sim_pures
    iapply simExpr_base (Λ := simpLang)
    iright
    iexists v
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    iexists u
    dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
    iframe H Hl
  case false =>
    iapply simExpr_base (Λ := simpLang)
    ileft
    unfold liftPost
    iexists sv(#()), sv(#())
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    isplitr
    · itrivial
    apply pure_intro
    rfl

@[rocq_alias simuliris.simulang.simple_inv.examples.while.loop_rec']
theorem loop_rec' :
    ⊢ Ident.ofString "rec" @ₜ input_rec -∗
      log_rel (.call sl(f#"rec") sl(#true)) input_loop := by
  iintro #Hrec
  log_rel
  iintro !> %π -
  source_alloc l as Hl Hf
  sim_pures
  to_sim
  iapply sim_rec_while
    (fun vt => iprop(∃ vs, val_rel vt vs ∗ l ↦s vs)) input_rec _ (Ident.ofString "rec") π
    $$ [Hl] Hrec
  · iexists sv(#true)
    iframe Hl
    apply pure_intro
    rfl
  iintro !> %vt ⟨%vs, Hv, Hl⟩
  unfold applyFunc input_rec
  simpl_subst
  sim_pures
  source_load
  while_discr_source
  iintro %hb
  obtain ⟨b, rfl⟩ := hb
  icases genValRel_litbool_source $$ Hv with %rfl
  sim_pures
  cases b <;> sim_pures
  case true =>
    sim_bind (.call _ _) (.call _ _)
    to_sim
    iapply sim_call π _ _ _ _ _ _ rfl rfl
    · apply pure_intro
      rfl
    iintro %u %v H
    rw [show Expr.val u = Simuliris.ofVal (Λ := simpLang) u from rfl,
      show Expr.val v = Simuliris.ofVal (Λ := simpLang) v from rfl]
    iapply liftPost_val (Λ := simpLang) _ u v
    source_store
    sim_pures
    iapply simExpr_base (Λ := simpLang)
    iright
    iexists u
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    iexists v
    dsimp only [extRel, sheapGS_simulirisGS, sheapExtRel, simpleInv]
    iframe H Hl
  case false =>
    iapply simExpr_base (Λ := simpLang)
    ileft
    unfold liftPost
    iexists sv(#()), sv(#())
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      rfl
    isplitr
    · itrivial
    apply pure_intro
    rfl

end Simuliris.SimuLang.SimpleInv.Examples.While
