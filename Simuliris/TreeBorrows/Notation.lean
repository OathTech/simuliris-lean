/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/notation.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.LangBase

/-! Use `tb(...)` for expressions and `tbr(...)` for results.
A tilde splices a Lean term. Identifiers and strings name object variables. -/

@[expose] public section

namespace Simuliris.TreeBorrows

scoped instance : Coe Result Expr := ⟨ofResult⟩
scoped instance : Coe Ident Expr := ⟨Expr.var⟩
scoped instance : Coe Value Expr := ⟨Expr.val⟩
scoped instance : Coe Value Result := ⟨Result.val⟩

meta section
open Lean

declare_syntax_cat tb_exp
declare_syntax_cat tb_binder
declare_syntax_cat tb_result

syntax:max "tb(" tb_exp ")" : term
syntax:max "tbr(" tb_result ")" : term
syntax:max "tbBinder(" tb_binder ")" : term

syntax:max ident : tb_binder
syntax:max str : tb_binder
syntax:max "_" : tb_binder
syntax:max "~" term:max : tb_binder

macro_rules
  | `(tbBinder($i:ident)) => `(Binder.named (Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false))))
  | `(tbBinder($s:str)) => `(Binder.named (Ident.ofString $s))
  | `(tbBinder(_)) => `(Binder.anon)
  | `(tbBinder(~$t)) => pure t

syntax:max ident : tb_exp
syntax:max str : tb_exp
syntax:max "(" tb_exp ")" : tb_exp
syntax:max "~" term:max : tb_exp
syntax:max "~" term:max : tb_result
syntax:max "#[" term,* "]" : tb_exp
syntax:max "#" term:max : tb_exp
syntax:max "#" term:max : tb_result

macro_rules
  | `(tb($i:ident)) => `(Expr.var (Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false))))
  | `(tb($s:str)) => `(Expr.var (Ident.ofString $s))
  | `(tb(($e))) => `(tb($e))
  | `(tb(~$t)) => pure t
  | `(tbr(~$t)) => pure t
  | `(tb(#[$vs,*])) => `(Expr.val [$vs,*])
  | `(tbr(#$v)) => `(Result.val $v)
  | `(tb(#$v)) => `(Expr.val $v)

syntax:100 "&" tb_exp:100 : tb_exp
syntax:99 "*{" term "}" tb_exp:99 : tb_exp
syntax:10 "case: " tb_exp " of " "[" tb_exp,* "]" : tb_exp
syntax:10 "case: " tb_exp " of " "~" term:max : tb_exp
syntax:10 "if: " tb_exp " then " tb_exp " else " tb_exp : tb_exp
syntax:max "while: " tb_exp " do " tb_exp " od" : tb_exp
scoped notation "☠" => Scalar.poison

macro_rules
  | `(tb(&$e)) => `(Expr.ref tb($e))
  | `(tb(*{$t} $e)) => `(Expr.deref (Expr.copy tb($e)) $t)
  | `(tb(case: $e of [$es,*])) => `(Expr.case_ tb($e) [$[tb($es)],*])
  | `(tb(case: $e of ~$es)) => `(Expr.case_ tb($e) $es)
  | `(tb(if: $e then $a else $b)) => `(Expr.case_ tb($e) [tb($b), tb($a)])
  | `(tb(while: $a do $b od)) => `(Expr.while_ tb($a) tb($b))

syntax:25 tb_exp:25 " <- " tb_exp:26 : tb_exp
syntax:65 tb_exp:65 " + " tb_exp:66 : tb_exp
syntax:65 tb_exp:65 " - " tb_exp:66 : tb_exp
syntax:50 tb_exp:51 " ≤ " tb_exp:51 : tb_exp
syntax:50 tb_exp:51 " < " tb_exp:51 : tb_exp
syntax:50 tb_exp:51 " = " tb_exp:51 : tb_exp
syntax:65 tb_exp:65 " +ₗ " tb_exp:66 : tb_exp
syntax:10 "let: " tb_binder " := " tb_exp " in " tb_exp : tb_exp
syntax:15 tb_exp:16 " ;; " tb_exp:10 : tb_exp
scoped syntax:max "Skip" : tb_exp

macro_rules
  | `(tb($a <- $b)) => `(Expr.write tb($a) tb($b))
  | `(tb($a + $b)) => `(Expr.binOp .add tb($a) tb($b))
  | `(tb($a - $b)) => `(Expr.binOp .sub tb($a) tb($b))
  | `(tb($a ≤ $b)) => `(Expr.binOp .le tb($a) tb($b))
  | `(tb($a < $b)) => `(Expr.binOp .lt tb($a) tb($b))
  | `(tb($a = $b)) => `(Expr.binOp .eq tb($a) tb($b))
  | `(tb($a +ₗ $b)) => `(Expr.binOp .offset tb($a) tb($b))
  | `(tb(let: $x := $a in $b)) => `(Expr.let_ tbBinder($x) tb($a) tb($b))
  | `(tb($a ;; $b)) => `(Expr.let_ Binder.anon tb($a) tb($b))
  | `(tb(Skip)) => `(tb(#[☠] ;; #[☠]))

-- As in the result scope in Rocq, these two forms denote expressions.
syntax:10 "let: " tb_binder " := " tb_exp " in " tb_exp : tb_result
syntax:15 tb_exp:16 " ;; " tb_exp:10 : tb_result
macro_rules
  | `(tbr(let: $x := $a in $b)) => `(tb(let: $x := $a in $b))
  | `(tbr($a:tb_exp ;; $b:tb_exp)) => `(tb($a ;; $b))

end

open Lean.Elab.Tactic in
@[rocq_alias simuliris.tree_borrows.notation.solve_closed]
meta def solveClosed : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | exact Closed.mk rfl
    | apply Closed.mk
      solve | simp_all [isClosed, isClosedList, binderList]))

scoped elab (priority := high) "solve_closed" : tactic => solveClosed

/- Lean's type class search does not run tactic hints. Mirror the Boolean
   clauses to propagate the same check through a symbolic expression. -/
namespace Closed

instance {xs v} : Closed xs (.val v) := ⟨rfl⟩
instance {xs l tg t} : Closed xs (.place l tg t) := ⟨rfl⟩
instance {xs t} : Closed xs (.alloc t) := ⟨rfl⟩
instance {xs} : Closed xs .initCall := ⟨rfl⟩
instance {x xs} : Closed (x :: xs) (.var x) := by solve_closed
instance (priority := low) {x y xs} [h : Closed xs (.var x)] : Closed (y :: xs) (.var x) := by
  have hx : x ∈ xs := of_decide_eq_true h.closed
  solve_closed

instance {xs op a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.binOp op a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.write a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.while_ a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.conc a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.proj a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.call a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b pk im t k} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.retag a b pk im t k) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a b} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.let_ .anon a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs x a b} [ha : Closed xs a] [hb : Closed (x :: xs) b] :
    Closed xs (.let_ (.named x) a b) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
instance {xs a} [ha : Closed xs a] :
    Closed xs (.case_ a []) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, rfl⟩⟩
instance {xs a b bs} [hb : Closed xs b] [hc : Closed xs (.case_ a bs)] :
    Closed xs (.case_ a (b :: bs)) := by
  have h := hc.closed
  rw [isClosed, Bool.and_eq_true] at h
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.1, Bool.and_eq_true_iff.mpr ⟨hb.closed, h.2⟩⟩⟩

instance {xs e} [h : Closed xs e] : Closed xs (.fork e) := ⟨h.closed⟩
instance {xs e} [h : Closed xs e] : Closed xs (.copy e) := ⟨h.closed⟩
instance {xs e t} [h : Closed xs e] : Closed xs (.deref e t) := ⟨h.closed⟩
instance {xs e} [h : Closed xs e] : Closed xs (.ref e) := ⟨h.closed⟩
instance {xs e} [h : Closed xs e] : Closed xs (.free e) := ⟨h.closed⟩
instance {xs e} [h : Closed xs e] : Closed xs (.endCall e) := ⟨h.closed⟩

end Closed
end Simuliris.TreeBorrows
