/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/notation.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.LangBase

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Use `sb(...)` for expressions, `sbr(...)` for results and `sbt(...)` for types.
A tilde splices a Lean term. Identifiers and strings name object variables. -/

@[expose] public section

namespace Simuliris.StackedBorrows

scoped instance : Coe Result Expr := ⟨ofResult⟩
scoped instance : Coe Ident Expr := ⟨Expr.var⟩
scoped instance : Coe Value Expr := ⟨Expr.val⟩
scoped instance : Coe Value Result := ⟨Result.val⟩

meta section
open Lean

declare_syntax_cat sb_type
declare_syntax_cat sb_exp
declare_syntax_cat sb_binder
declare_syntax_cat sb_result

syntax:max "sbt(" sb_type ")" : term
syntax:max "sb(" sb_exp ")" : term
syntax:max "sbr(" sb_result ")" : term
syntax:max "sbBinder(" sb_binder ")" : term

syntax:max ident : sb_binder
syntax:max str : sb_binder
syntax:max "_" : sb_binder
syntax:max "~" term:max : sb_binder

macro_rules
  | `(sbBinder($i:ident)) => `(Binder.named (Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false))))
  | `(sbBinder($s:str)) => `(Binder.named (Ident.ofString $s))
  | `(sbBinder(_)) => `(Binder.anon)
  | `(sbBinder(~$t)) => pure t

syntax:max ident : sb_exp
syntax:max str : sb_exp
syntax:max "(" sb_exp ")" : sb_exp
syntax:max "~" term:max : sb_exp
syntax:max "~" term:max : sb_result
syntax:max "#[" term,* "]" : sb_exp
syntax:max "#" term:max : sb_exp
syntax:max "#" term:max : sb_result

macro_rules
  | `(sb($i:ident)) => `(Expr.var (Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false))))
  | `(sb($s:str)) => `(Expr.var (Ident.ofString $s))
  | `(sb(($e))) => `(sb($e))
  | `(sb(~$t)) => pure t
  | `(sbr(~$t)) => pure t
  | `(sb(#[$vs,*])) => `(Expr.val [$vs,*])
  | `(sbr(#$v)) => `(Result.val $v)
  | `(sb(#$v)) => `(Expr.val $v)

syntax:max "~" term:max : sb_type
syntax:max "(" sb_type ")" : sb_type
scoped syntax:max "int" : sb_type
syntax:100 "&mut " sb_type:100 : sb_type
syntax:100 "&" sb_type:100 : sb_type
syntax:100 "*mut " sb_type:100 : sb_type
syntax:100 "*const " sb_type:100 : sb_type
syntax:max "Box<" sb_type ">" : sb_type

macro_rules
  | `(sbt(~$t)) => pure t
  | `(sbt(($t))) => `(sbt($t))
  | `(sbt(int)) => `(Ty.fixedSize 1)
  | `(sbt(&mut $t)) => `(Ty.reference (.refPtr .mutable) sbt($t))
  | `(sbt(&$t)) => `(Ty.reference (.refPtr .immutable) sbt($t))
  | `(sbt(*mut $t)) => `(Ty.reference (.rawPtr .mutable) sbt($t))
  | `(sbt(*const $t)) => `(Ty.reference (.rawPtr .immutable) sbt($t))
  -- The pinned Box notation expands to a mutable raw pointer (notation.v:54).
  | `(sbt(Box<$t>)) => `(Ty.reference (.rawPtr .mutable) sbt($t))

syntax:100 "&" sb_exp:100 : sb_exp
syntax:99 "*{" sb_type "}" sb_exp:99 : sb_exp
syntax:10 "case: " sb_exp " of " "[" sb_exp,* "]" : sb_exp
syntax:10 "case: " sb_exp " of " "~" term:max : sb_exp
syntax:10 "if: " sb_exp " then " sb_exp " else " sb_exp : sb_exp
syntax:max "while: " sb_exp " do " sb_exp " od" : sb_exp
scoped notation "☠" => Scalar.poison

macro_rules
  | `(sb(&$e)) => `(Expr.ref sb($e))
  | `(sb(*{$t} $e)) => `(Expr.deref (Expr.copy sb($e)) sbt($t))
  | `(sb(case: $e of [$es,*])) => `(Expr.case_ sb($e) [$[sb($es)],*])
  | `(sb(case: $e of ~$es)) => `(Expr.case_ sb($e) $es)
  | `(sb(if: $e then $a else $b)) => `(Expr.case_ sb($e) [sb($b), sb($a)])
  | `(sb(while: $a do $b od)) => `(Expr.while_ sb($a) sb($b))

syntax:25 sb_exp:25 " <- " sb_exp:26 : sb_exp
syntax:65 sb_exp:65 " + " sb_exp:66 : sb_exp
syntax:65 sb_exp:65 " - " sb_exp:66 : sb_exp
syntax:50 sb_exp:51 " ≤ " sb_exp:51 : sb_exp
syntax:50 sb_exp:51 " < " sb_exp:51 : sb_exp
syntax:50 sb_exp:51 " = " sb_exp:51 : sb_exp
syntax:65 sb_exp:65 " +ₗ " sb_exp:66 : sb_exp
syntax:10 "let: " sb_binder " := " sb_exp " in " sb_exp : sb_exp
syntax:15 sb_exp:16 " ;; " sb_exp:10 : sb_exp
scoped syntax:max "Skip" : sb_exp

macro_rules
  | `(sb($a <- $b)) => `(Expr.write sb($a) sb($b))
  | `(sb($a + $b)) => `(Expr.binOp .add sb($a) sb($b))
  | `(sb($a - $b)) => `(Expr.binOp .sub sb($a) sb($b))
  | `(sb($a ≤ $b)) => `(Expr.binOp .le sb($a) sb($b))
  | `(sb($a < $b)) => `(Expr.binOp .lt sb($a) sb($b))
  | `(sb($a = $b)) => `(Expr.binOp .eq sb($a) sb($b))
  | `(sb($a +ₗ $b)) => `(Expr.binOp .offset sb($a) sb($b))
  | `(sb(let: $x := $a in $b)) => `(Expr.let_ sbBinder($x) sb($a) sb($b))
  | `(sb($a ;; $b)) => `(Expr.let_ Binder.anon sb($a) sb($b))
  | `(sb(Skip)) => `(sb(#[☠] ;; #[☠]))

-- As in the result scope in Rocq, these two forms denote expressions.
syntax:10 "let: " sb_binder " := " sb_exp " in " sb_exp : sb_result
syntax:15 sb_exp:16 " ;; " sb_exp:10 : sb_result
macro_rules
  | `(sbr(let: $x := $a in $b)) => `(sb(let: $x := $a in $b))
  | `(sbr($a:sb_exp ;; $b:sb_exp)) => `(sb($a ;; $b))

end

open Lean.Elab.Tactic in
@[rocq_alias simuliris.stacked_borrows.notation.solve_closed]
meta def solveClosed : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | exact Closed.mk rfl
    | apply Closed.mk
      solve | simp_all [isClosed, isClosedList, binderList]))

elab "solve_closed" : tactic => solveClosed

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
instance {xs a b pk t k} [ha : Closed xs a] [hb : Closed xs b] :
    Closed xs (.retag a b pk t k) := ⟨Bool.and_eq_true_iff.mpr ⟨ha.closed, hb.closed⟩⟩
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
end Simuliris.StackedBorrows
