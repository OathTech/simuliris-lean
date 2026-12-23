module

public import Simuliris.SimuLang.Proofmode
import Simuliris.SimuLang.GenValRel

namespace Simuliris.SimuLang.Test
open Iris Iris.BI SimpLang
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)
local notation "tred" => targetRed (Λ := simpLang)
local notation "sred" => sourceRed (Λ := simpLang)
local notation "simE" => simExpr (Λ := simpLang)
local notation "simV" => sim (Λ := simpLang)

section
-- A zero-step witness is valid explicitly. Repetition must skip it,
-- reduce the inner projection, and then stop at the load.
local instance zeroSteps (e : Expr) :
    PureExec (Λ := simpLang) True 0 (.load .sc e) (.load .sc e) := ⟨fun _ => .rfl _⟩

example (v w : Val) (Ψ : Expr → IProp GF) :
    ⊢ tred (.load .sc (.val v)) Ψ -∗ tred (.load .sc (.fst (.val (.pair v w)))) Ψ := by
  iintro H
  target_pure (.load _ _)
  target_pures
  iexact H
end

-- Repeating zero steps is valid only on a simulation or reduction goal.
example (P : IProp GF) : P ⊢ P := by
  fail_if_success sim_pures
  fail_if_success sim_pures_int
  exact Iris.BI.entails_refl

example (π : ThreadId) (eₜ eₛ : Expr) (Φ : Val → Val → IProp GF) :
    ⊢ simV Φ π eₜ eₛ -∗ simV Φ π eₜ eₛ := by
  iintro H
  to_sim
  to_target
  to_source
  to_sim
  sim_finish
  iexact H


example (π : ThreadId) (v w : Val) (Φ : Val → Val → IProp GF) :
    ⊢ Φ v w -∗ simV Φ π (.val v) (.val w) := by
  iintro H
  to_source
  source_finish
  to_target
  target_finish
  sim_val
  imodintro
  iexact H

example (π : ThreadId) (v w : Val) (Φ : Val → Val → IProp GF) :
    ⊢ (|==> Φ v w) -∗ simV (fun x y => iprop(|==> Φ x y)) π (.val v) (.val w) := by
  iintro H
  sim_val
  iexact H


example (π : ThreadId) (Φ : Val → Val → IProp GF) :
    ⊢ Φ sv(#7) sv(#7) -∗ simV Φ π sl(let: x := #3 in x + #4) sl(if: #true then #7 else #0) := by
  iintro H
  sim_pures
  sim_val
  imodintro
  iexact H

-- The tag tests in examples/sum.v must compute even without a pending substitution.
example (π : ThreadId) (Φ : Val → Val → IProp GF) :
    ⊢ Φ sv(#7) sv(#7) -∗ simV Φ π
      sl(if: #2 = #1 then #0 else #7) sl(if: #2 = #2 then #7 else #0) := by
  iintro H
  sim_pures
  sim_val
  imodintro
  iexact H

example (π : ThreadId) (v w : Val) (Φ : Val → Val → IProp GF) :
    ⊢ Φ v w -∗ simV Φ π (.fst (.pair (.val v) (.val w))) (.snd (.val (.pair v w))) := by
  iintro H
  target_pair
  target_proj
  source_proj
  sim_val
  imodintro
  iexact H

private def loop (e : Expr) : Expr := .while_ sl(#false) e

example (Ψ : Expr → IProp GF) (e : Expr) :
    ⊢ Ψ sl(#()) -∗ tred (loop e) Ψ := by
  iintro H
  fail_if_success target_pure _
  target_while
  target_if_false
  imodintro
  iexact H


private def branch : Bool := true
private def sequencing : Binder := .anon
private def equality : BinOp := .eq

example (Ψ : Expr → IProp GF) :
    ⊢ Ψ sl(#2) -∗ tred (.let_ sequencing sl(#1) sl(if: #branch then #2 else #3)) Ψ := by
  iintro H
  target_seq
  target_if_true
  imodintro
  iexact H

example (v w : Val) (Ψ : Expr → IProp GF) (h : True → ValsCompareSafe v w) :
    ⊢ Ψ (.val (.lit (.bool (decide (v = w))))) -∗ tred (.binOp equality (.val v) (.val w)) Ψ := by
  iintro H
  target_pures
  target_binop
  · exact h trivial
  · imodintro
    iexact H


example (π : ThreadId) (v w : Val) (Φ : Val → Val → IProp GF) :
    ⊢ Φ v w -∗ simV Φ π (.fst (.pair (.val v) (.val w))) (.snd (.pair (.val v) (.val w))) := by
  iintro H
  sim_bind (.pair _ _) (.pair _ _)
  sim_pures
  sim_val
  sim_pures
  sim_val
  imodintro
  iexact H


example (π : ThreadId) (t u : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π t u -∗ simE Φ π t u := by
  iintro H
  sim_apply H

example (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ tred t (fun u => tred (.fst u) Ψ) -∗ tred (.fst (.ite sl(#true) t sl(#()))) Ψ := by
  iintro H
  fail_if_success target_apply H
  target_smart_apply H

-- A retry callback can choose one step at a time and resume in the
-- original judgment. The source case needs two invocations.
open Lean Elab Tactic in
local elab "retry_source_if " lem:pmTerm : tactic =>
  SimProof.sourceApplyCore lem SimProof.applyHyp fun retry => do
    evalTactic (← `(tactic| source_if_false))
    retry ()

example (π : ThreadId) (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ sred t π Ψ -∗ sred (.ite sl(#false) t (.ite sl(#false) t t)) π Ψ := by
  iintro H
  fail_if_success source_apply H
  retry_source_if H

open Lean Elab Tactic in
local elab "retry_sim_if " lem:pmTerm : tactic =>
  SimProof.simApplyCore lem SimProof.applyHyp fun retry => do
    evalTactic (← `(tactic| target_if_true))
    retry ()

example (π : ThreadId) (t u : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π t u -∗ simE Φ π (.ite sl(#true) t t) u := by
  iintro H
  fail_if_success sim_apply H
  retry_sim_if H

private theorem targetId (t : Expr) (Ψ : Expr → IProp GF) : ⊢ tred t Ψ -∗ tred t Ψ := by
  iintro H
  iexact H

-- Applying targetId succeeds at the root. Reject that application *after*
-- it has consumed the temporary hypothesis, and require a second attempt.
open Lean Elab Tactic in
local elab "target_inside " lem:pmTerm : tactic =>
  SimProof.targetApplyCore lem (fun h => do
    SimProof.applyHyp h
    let (e, _) ← SimTactic.redArgs (← SimTactic.expect .target)
    guard (!e.isAppOf ``SimpLang.Expr.fst))
    (fun _ => throwError "no inner context accepted the lemma")

example (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ tred t (fun u => tred (.fst u) Ψ) -∗ tred (.fst t) Ψ := by
  iintro H
  target_inside targetId
  iexact H

-- The expression that selects the instance is known only after applying the lemma.
private class IsFst (t : Expr) where
  arg : Expr
  eq : t = .fst arg

private instance (u : Expr) : IsFst (.fst u) := ⟨u, rfl⟩

private theorem atFst (t : Expr) [p : IsFst t] (Ψ : Expr → IProp GF) :
    ⊢ tred (.fst p.arg) Ψ -∗ tred t Ψ := by
  rw [← p.eq]
  iintro H
  iexact H

example (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ tred (.fst t) Ψ -∗ tred (.fst t) Ψ := by
  iintro H
  target_apply atFst
  iexact H

example (f : Ident) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ f @ₜ (Ident.ofString "x", sl(x)) -∗ (f @ₜ (Ident.ofString "x", sl(x)) -∗ Ψ (.val v)) -∗
      tred (.call sl(f#f) (.val v)) Ψ := by
  iintro Hf H
  target_call
  imodintro
  iapply H $$ Hf

example (π : ThreadId) (f : Ident) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ f @ₛ (Ident.ofString "x", sl(x)) -∗ (f @ₛ (Ident.ofString "x", sl(x)) -∗ Ψ (.val v)) -∗
      sred (.call sl(f#f) (.val v)) π Ψ := by
  iintro #Hf H
  source_call
  imodintro
  iapply H $$ Hf


-- The rule must see through both a named operation and a named value operand.
private def writeCell (l : Loc) (v : Val) := sl(#l <- &v)
private def cellAddr (l : Loc) : simpLang.expr := sl(#l)

private theorem targetWriteRead (v v' : Val) (l : Loc) :
    ⊢ l ↦t v -∗ tred (.let_ .anon (writeCell l v') (.load .sc (cellAddr l)))
      (fun t => iprop(⌜t = .val v'⌝ ∗ l ↦t v')) := by
  iintro Hl
  target_store
  target_load
  imodintro
  iframe Hl
  ipureintro
  rfl

example (Ψ : Expr → IProp GF) :
    ⊢ Ψ sl(#()) -∗ tred (.let_ (.named (Ident.ofString "x")) sl(ref #3) Free(sl(x))) Ψ := by
  iintro H
  target_alloc l as Hl Hsize
  target_free
  imodintro
  iexact H


example (Ψ : Expr → IProp GF) (v : Val) :
    ⊢ Ψ sl(#()) -∗ tred (.let_ (.named (Ident.ofString "x")) (.allocN sl(#2) (.val v))
      (.freeN sl(#2) sl(x))) Ψ := by
  iintro H
  target_alloc l as Hl Hsize
  · decide
  target_free
  · simp
  imodintro
  iexact H

example (v : Val) :
    ⊢ tred (Alloc(.val v)) (fun e => iprop(∃ l : Loc, ⌜e = sl(#l)⌝ ∗ l ↦t v)) := by
  target_alloc l as Hl _
  imodintro
  iexists l
  iframe Hl
  ipureintro
  rfl


section
variable [SHeapInvStateIndependent (GF := GF)]

example (v v' : Val) (π : ThreadId) (l : Loc) :
    ⊢ l ↦s v -∗ sred (.let_ .anon (.store .sc sl(#l) (.val v')) (.load .na1 sl(#l))) π
      (fun t => iprop(⌜t = .val v'⌝ ∗ l ↦s v')) := by
  iintro Hl
  source_store
  source_load
  imodintro
  iframe Hl
  ipureintro
  rfl

example (π : ThreadId) (Ψ : Expr → IProp GF) (v : Val) :
    ⊢ Ψ sl(#()) -∗ sred (.let_ (.named (Ident.ofString "x")) (.allocN sl(#2) (.val v))
      (.freeN sl(#2) sl(x))) π Ψ := by
  iintro H
  source_alloc l as Hl Hsize
  · decide
  source_free
  · simp
  imodintro
  iexact H

private theorem fractionalLoads (π : ThreadId) (v : Val) (l : Loc) (q : Qp) :
    ⊢ l ↦t{q} v -∗ l ↦s{q} v -∗
      simV (fun _ _ => iprop(l ↦t{q} v ∗ l ↦s{q} v)) π sl(!#l) sl(!ˢᶜ#l) := by
  iintro Ht Hs
  target_load
  source_load
  sim_val
  imodintro
  iframe Ht Hs

end

example (l : Loc) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦s v -∗ tred sl(!#l) Ψ -∗ tred sl(!#l) Ψ := by
  iintro Hs H
  fail_if_success target_load
  iexact H

-- A store must replace a full spatial entry. An arbitrary read share does not suffice.
example (l : Loc) (v w : Val) (q : Qp) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t{q} v -∗ tred (.store .sc sl(#l) (.val w)) Ψ -∗
      tred (.store .sc sl(#l) (.val w)) Ψ := by
  iintro Hl H
  fail_if_success target_store
  iexact H

example (l : Loc) (v : Val) (Ψ : Expr → IProp GF) :
    ⊢ l ↦t v -∗ tred (Free(sl(#l))) Ψ -∗ tred (Free(sl(#l))) Ψ := by
  iintro Hl H
  fail_if_success target_free
  iexact H


-- Safety substitutes v, preserving both an unrelated equality and a
-- disjunction that depends on the substituted value.
example (π : ThreadId) (v : Val) (e f : Expr) (Ψ : Expr → IProp GF)
    (i j : Nat) (_ : i = j) (P Q : Val → Prop) (h : P v ∨ Q v) :
    ⊢ (∀ b : Bool, sred (.ite sl(#b) e f) π Ψ) -∗
      sred (.ite (.val v) e f) π Ψ := by
  iintro H
  discr_source
  guard_hyp i : Nat
  guard_hyp j : Nat
  guard_hyp h
  iapply H

-- The safety fact itself has two cases. Both operands must be exposed.
example (π : ThreadId) (v w t : Val) (Φ : Expr → Expr → IProp GF) (P Q : Prop) (_ : P ∨ Q) :
    ⊢ (∀ i : Int, ∀ j : Int, simE Φ π (.val t) (.binOp .and sl(#i) sl(#j))) -∗
      (∀ a : Bool, ∀ b : Bool, simE Φ π (.val t) (.binOp .and sl(#a) sl(#b))) -∗
      simE Φ π (.val t) (.binOp .and (.val v) (.val w)) := by
  iintro Hi Hb
  discr_source
  · iapply Hi
  · iapply Hb

example (π : ThreadId) (v : Val) (e f t : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ (∀ b : Bool, simE Φ π t (.ite sl(#b) e f)) -∗
      simE Φ π t (.ite (.val v) e f) := by
  iintro H
  discr_source
  iapply H

example (P : SimpLang.Prog) (σ : State) (Φ : Expr → State → Prop) (e : Expr) :
    SafeReach (Λ := simpLang) P e σ (PostInEctx (Λ := simpLang) Φ) →
    SafeReach (Λ := simpLang) P (.fst e) σ (PostInEctx (Λ := simpLang) Φ) := by
  intro h
  safe_reach_fill e
  exact h

example (P : SimpLang.Prog) (σ : State) (Φ : Expr → State → Prop) (e : Expr) :
    SafeReach (Λ := simpLang) P e σ (fun t σ' => SafeReach (Λ := simpLang) P (.fst t) σ' Φ) →
    SafeReach (Λ := simpLang) P (.fst e) σ Φ := by
  intro h
  safe_reach_bind e
  exact h

-- A pattern may fill its wildcard, but the program witness belongs to a different goal.
example (P : SimpLang.Prog) (σ : State) :
    ∃ e : Expr, SafeReach (Λ := simpLang) P (.fst (.snd e)) σ
      (PostInEctx (Λ := simpLang) (fun t _ => ∃ x, t = .snd x)) := by
  refine ⟨?_, ?_⟩
  rotate_left
  fail_if_success safe_reach_fill (.snd sl(#42))
  safe_reach_fill (.snd _)
  exact safe_reach_refl _ _ _ _ (post_in_ectx_intro _ _ _ ⟨_, rfl⟩)
  exact sl(#0)

-- The pure solver can use a comparison fact or either unboxed operand.
example (v w : Val) (h : ValsCompareSafe v w) : ValsCompareSafe v w := by
  solve_pure_sidecond

example (v w : Val) (h : ValIsUnboxed w) : ValsCompareSafe v w := by
  solve_pure_sidecond

example (v w : Val) (h : ValIsUnboxed v) : ValsCompareSafe v w ∧ True := by
  constructor
  solve_pure_sidecond
  trivial

-- A disjunction can follow without either side being provable in isolation.
example (P Q : Prop) (h : P ∨ Q) : P ∨ Q := by
  source_stuck_sidecond

example (P Q : Prop) : (P ∨ Q) → Q ∨ P := by
  source_stuck_sidecond

example (v : Val) (h : ∃ b : Bool, v = .lit (.bool b)) :
    v ≠ .lit .unit ∧ (False ∨ v ≠ .lit (.int 0)) := by
  source_stuck_sidecond


example (threadOwn : ThreadId → IProp GF) :
    ⊢ genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn sl(#()) sl(#()) := by
  log_rel
  iintro !> %π Hπ
  sim_val
  imodintro
  iframe
  ipureintro
  rfl

example (threadOwn : ThreadId → IProp GF) :
    ⊢ genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn
      (.var (Ident.ofString "x")) (.var (Ident.ofString "x")) := by
  log_rel
  iintro %t %s %h !> %π Hπ
  sim_val
  imodintro
  iframe
  ipureintro
  exact h

-- No variable binders are needed for an already closed fragment.
example (threadOwn : ThreadId → IProp GF) (e : Expr) (x : Ident)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [])
    (_ : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x]) :
    ⊢ (□ ∀ π, threadOwn π -∗
        sim (Λ := simpLang) (fun v w => iprop(threadOwn π ∗ ⌜v = w⌝)) π e e) -∗
      genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn e e := by
  iintro #H
  log_rel
  iintro !> %π Hπ
  iapply H $$ Hπ

-- Finding a duplicate must not assign the missing identifier.
open Lean Meta Qq in
run_meta do
  let x ← mkFreshExprMVarQ q(Simuliris.Ident)
  let names ← SimProof.freeNames q(.var $x) q(.var (Simuliris.Ident.ofString "x"))
  if ← x.mvarId!.isAssigned then throwError "assigned a free name {← instantiateMVars x}"
  unless names.length == 2 do throwError "lost distinct free names {names}"

-- The last occurrences are [y,x]. The first revert is for y, so x is outermost.
private def repTerm := sl((x, (y, x)))
example (threadOwn : ThreadId → IProp GF) :
    ⊢ genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn repTerm repTerm := by
  log_rel
  iintro %tx %sx %hx %ty %sy %hy !> %π Hπ
  sim_pures
  sim_val
  imodintro
  iframe
  ipureintro
  guard_target = Val.pair tx (.pair ty tx) = Val.pair sx (.pair sy sx)
  rw [hx, hy]

-- The two contexts differ. The pattern at simulang/proofmode.v:814
-- tries to decompose the thread index and the target instead.
example (π : ThreadId) (t u : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simV (fun a b => simE Φ π (.fst (.val a)) (.snd (.val b))) π t u -∗
      simE Φ π (.fst t) (.snd u) := by
  iintro H
  sim_apply H

example (π : ThreadId) (t u : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simV (fun a b => simE Φ π (.fst (.val a)) (.snd (.val b))) π t u -∗
      simE Φ π (.fst (.ite sl(#true) t sl(#()))) (.snd u) := by
  iintro H
  fail_if_success sim_apply H
  sim_smart_apply H

example (π : ThreadId) (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ sred t π (fun u => sred (.fst u) π Ψ) -∗ sred (.fst t) π Ψ := by
  iintro H
  source_bind t
  iexact H

example (Ψ : Expr → IProp GF) :
    ⊢ Ψ sl(#()) -∗ tred (.let_ (.named (Ident.ofString "x")) sl(ref #3) Free(sl(x))) Ψ := by
  iintro H
  fail_if_success target_alloc l as H Hsize
  fail_if_success target_alloc l as Hl Hl
  target_alloc l
  target_free
  imodintro
  iexact H

example (threadOwn : ThreadId → IProp GF) (e : Expr) :
    ⊢ genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn e e -∗
      genLogRel (Λ := simpLang) (fun t s => iprop(⌜t = s⌝)) threadOwn e e := by
  iintro #H
  fail_if_success log_rel
  iexact H

private theorem openTerm (threadOwn : ThreadId → IProp GF) (R : Loc → Loc → IProp GF)
    [∀ t s, Persistent (R t s)] :
    ⊢ genLogRel (Λ := simpLang) (genValRel R) threadOwn sl(x) sl(x) := by
  log_rel
  iintro %t %s #H !> %π Hπ
  sim_val
  imodintro
  iframe Hπ H

#print axioms tac_sim_bind
#print axioms tac_target_red_allocN
#print axioms tac_source_red_freeN
#print axioms tac_source_red_store
#print axioms tac_target_red_call
#print axioms tac_sim_to_sim_expr
#print axioms fractionalLoads
#print axioms targetWriteRead
#print axioms openTerm

end Simuliris.SimuLang.Test
