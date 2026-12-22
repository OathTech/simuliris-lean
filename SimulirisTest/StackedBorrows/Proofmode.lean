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
-- stdpp enumerates y before x. Reverting those binders introduces x first.
theorem twoVariableGoal : ⊢ logRel (GF := GF) sb(let: a := y in x) sb(x) := by
  log_rel
  iintro %xt %xs #Hx %yt %ys #Hy !> %π -
  simp only [subst_result]
  sim_pures
  simp only [subst_result]
  sim_val
  imodintro
  iframe Hx

theorem impossibleFree (π : ThreadId) (e : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π e (.free (ofResult (.val []))) := by
  discr_source
  contradiction

theorem impossibleFreeSource (π : ThreadId) (e : Expr) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π e (.free (ofResult (.val []))) := by
  to_source
  discr_source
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
#print axioms underLet
#print axioms underFree
#print axioms placeGoal
#print axioms resultGoal
#print axioms impossibleFree
#print axioms impossibleFreeSource

end Simuliris.StackedBorrows.Test
