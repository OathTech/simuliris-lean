module

import Simuliris.StackedBorrows.Proofmode

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)
open scoped SimProof

private def indexScalar : Scalar := .int 1
private def indexValue : Value := [indexScalar]
private def indexExpr : borLang.expr := Expr.val indexValue
private def projHelper : Expr := .proj (.val [.int 0, .int 1]) indexExpr

private def seqBinder : Binder := .anon
private def wrappedResult (r : Result) : Expr := ofResult r
private def sumOp : BinOp := .add

theorem namedSteps (r : Result) (Ψ : Expr → IProp GF) :
    ⊢ Ψ (.val [.int 1]) -∗ targetRed (Λ := borLang)
      (.let_ seqBinder (wrappedResult r)
        (.case_ indexExpr [.val [], .binOp sumOp (.val [.int 0]) indexExpr])) Ψ := by
  iintro H
  target_seq
  target_case
  target_pure _
  imodintro
  iexact H

theorem selectIndex (π : ThreadId) : ⊢ simV rrel π
    projHelper
    sb(if: #[.int 1] then #[.int 1] else #[.int 2]) := by
  sim_pures
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_int

theorem placeGoal (l : Loc) (t : Tag) (T : Ty) (π : ThreadId)
    (Φ : Result → Result → IProp GF) :
    ⊢ Φ (.place l t T) (.place l t T) -∗
      simV (fun r s => iprop(|==> Φ r s)) π (.place l t T) (.place l t T) := by
  iintro H
  sim_val
  imodintro
  iexact H

-- The general result rule imposes no relationship between the constructors.
example (l : Loc) (tag : Tag) (T : Ty) (v : Value) (π : ThreadId)
    (Φ : Result → Result → IProp GF) :
    ⊢ Φ (.val v) (.place l tag T) -∗ simV Φ π (.val v) (.place l tag T) := by
  iintro H
  sim_val
  imodintro
  iexact H

example (r : Result) (v : Value) (π : ThreadId) (Φ : Result → Result → IProp GF) :
    ⊢ Φ r (.val v) -∗ simV (fun t s => iprop(|==> Φ t s)) π (wrappedResult r) (.val v) := by
  iintro H
  sim_val
  imodintro
  iexact H

example (r : Result) (π : ThreadId) (Ψ : Expr → IProp GF) :
    ⊢ Ψ (ofResult r) -∗ sourceRed (Λ := borLang) (wrappedResult r) π Ψ := by
  iintro H
  source_result_head
  imodintro
  iexact H

example (e : Expr) (r : Result) (π : ThreadId) (Φ : Result → Result → IProp GF) :
    ⊢ simV Φ π e (ofResult r) -∗ simV Φ π e (ofResult r) := by
  iintro H
  fail_if_success sim_val
  iexact H

theorem resultGoal (r s : Result) (π : ThreadId) :
    ⊢ rrel r s -∗ simV rrel π (ofResult r) (ofResult s) := by
  iintro H
  sim_val
  imodintro
  iexact H

theorem underFree (l : Loc) (t : PtrId) (T : Ty) (v w : Value) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) (hv : v.length = tsize T) (hw : w.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} v -∗ l ↦s∗[.local_]{t} w -∗
      (t $$ᵏ .local_ -∗ Φ sb(#[☠]) sb(#[☠])) -∗
      simE Φ π (.free (.place l (.tagged t) T)) (.free (.place l (.tagged t) T)) := by
  iintro Htag Ht Hs H
  sim_apply (.free _) (.free _) using sim_free_local l t T v w Φ π hv hw $$ Htag Ht Hs as Htag
  iapply H $$ Htag

-- At the whole goal, default binding is a no-op. An explicit rule must
-- still match and can choose the more specific result continuation.
example (π : ThreadId) (Φ : Expr → Expr → IProp GF) (t u : Expr) :
    ⊢ simV (fun v w => simE Φ π (ofResult v) (ofResult w)) π t u -∗ simE Φ π t u := by
  iintro H
  sim_bind t u
  fail_if_success sim_bind_base True.intro t u
  sim_bind_base tac_sim_bind_val t u
  iexact H

-- A local rule must see two different contexts. A bad term or an
-- incompatible specialization leaves both the goal and H available.
theorem localBindRule (π : ThreadId) (Φ : Expr → Expr → IProp GF) (t u : Expr) :
    ⊢ simV (fun v w => simE Φ π (.free (ofResult v)) (.let_ .anon (ofResult w) t)) π t u -∗
      simE Φ π (.free t) (.let_ .anon u t) := by
  iintro H
  have localBind := @tac_sim_bind_val
  fail_if_success sim_bind_base True.intro t u
  fail_if_success sim_bind_base (show False from True.intro) t u
  fail_if_success sim_bind_base (@localBind GF _ [] []) t u
  have swapped := fun (ks kt : Ectx) => @localBind GF inferInstance kt ks
  sim_bind_base swapped t u
  iexact H

-- The local rule already fixes the evaluation contexts.
theorem specializedBindRule (π : ThreadId) (Φ : Expr → Expr → IProp GF) (t u : Expr) :
    ⊢ simE (fun v w => simE Φ π (.free v) w) π t u -∗ simE Φ π (.free t) u := by
  iintro H
  have bindHere := @tac_sim_bind GF inferInstance [.free] []
  sim_bind_base bindHere t u
  iexact H

-- The extra argument must be supplied, but the heap instance is
-- determined only when the conclusion matches the goal.
theorem partialBindRule (π : ThreadId) (Φ : Expr → Expr → IProp GF) (t u : Expr) :
    ⊢ simE (fun v w => simE Φ π (.free v) w) π t u -∗ simE Φ π (.free t) u := by
  iintro H
  have wrapped := fun (_ : True) => @tac_sim_bind
  fail_if_success sim_bind_base wrapped t u
  sim_bind_base (wrapped True.intro) t u
  iexact H

theorem underLet (π : ThreadId) :
    ⊢ simV rrel π sb(let: x := #[.int 1] in x) sb(let: x := #[.int 1] in x) := by
  sim_bind_val (.val _) (.val _)
  sim_val
  sim_pures
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_int

private def innerName : Ident := Ident.ofString "x"
private def innerBinder : Binder := .named innerName
private def innerLet (e : Expr) : borLang.expr := sb(let: ~innerBinder := ~e in x)
private def outerLet := sb(let: z := ~(innerLet sb(y)) in z)

theorem variableGoal : ⊢ logRel (GF := GF) outerLet sb(y) := by
  log_rel
  iintro %r %s #H !> %π -
  sim_pures
  sim_val
  imodintro
  iframe H

-- Keep the substitution on an unknown result until the client rewrites it.
-- Clients introduce free identifiers in ascending order.
theorem twoVariableGoal : ⊢ logRel (GF := GF) sb(let: a := x in b) sb(b) := by
  log_rel
  iintro %bt %bs #Hb %xt %xs #Hx !> %π -
  simp only [subst_result]
  sim_pures
  simp only [subst_result]
  sim_val
  imodintro
  iframe Hb

theorem impossibleFree (π : ThreadId) (e : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π e (.free (ofResult (.val []))) := by
  discr_source
  contradiction

theorem impossibleFreeSource (π : ThreadId) (e : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π e (.free (ofResult (.val []))) := by
  to_source
  have h : True ∨ False := .inl trivial
  discr_source
  guard_hyp h : True ∨ False
  contradiction

theorem bothCopies (l : Loc) (t : PtrId) (T : Ty) (v w : Value) (π : ThreadId)
    (hv : v.length = tsize T) (hw : w.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} v -∗ l ↦s∗[.local_]{t} w -∗ valueRel v w -∗
      simV rrel π (.copy (.place l (.tagged t) T)) (.copy (.place l (.tagged t) T)) := by
  iintro Htag Ht Hs Hv
  source_apply (.copy _) using source_copy_local w T l t _ π hw $$ Htag Hs as Hs Htag
  target_apply (.copy _) using target_copy_local v T l t _ hv $$ Htag Ht as Ht Htag
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iexact Hv

-- Repetition may not step a projection with an unsolved bound.
theorem invalidIndex (v : Value) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π (.proj (.val v) (.val [.int (-1)])) sb(#[☠]) -∗
      simE Φ π (.proj (.val v) (.val [.int (-1)])) sb(#[☠]) := by
  iintro H
  fail_if_success target_while
  sim_pures
  iexact H

#print axioms bothCopies
#print axioms invalidIndex
#print axioms tac_sim_bind
#print axioms tac_sim_bind_val
#print axioms tac_sim_place
#print axioms tac_sim_result
#print axioms tac_target_red_pure
#print axioms tac_source_red_pure
#print axioms selectIndex
#print axioms variableGoal
#print axioms twoVariableGoal
#print axioms localBindRule
#print axioms specializedBindRule
#print axioms partialBindRule
#print axioms underLet
#print axioms underFree
#print axioms placeGoal
#print axioms resultGoal
#print axioms impossibleFree
#print axioms impossibleFreeSource

end Simuliris.StackedBorrows.Test
