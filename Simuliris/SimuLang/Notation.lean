/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/notation.v at 669e5f6.

The quotation and printing support adapts Iris/HeapLang/Notation.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original author Michael Sammler.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
The syntax categories, precedence, tuple nesting and constructors here are SimuLang's.
-/
module

public import Simuliris.Simulation.Language
public import Simuliris.SimuLang.Lang
public import Lean.PrettyPrinter.Parenthesizer

/-! SimuLang expressions (`sl(...)`) and values (`sv(...)`). Prefix a Lean
term with `&` to splice it into a program. Ordinary variables and string
literals name variables of the object language. -/

@[expose] public section

namespace Simuliris.SimuLang.SimpLang

instance : Coe Int BaseLit := ⟨.int⟩
instance : Coe Bool BaseLit := ⟨.bool⟩
instance : Coe Loc BaseLit := ⟨.loc⟩
instance : Coe Val Expr := ⟨.val⟩
instance : Coe Ident Expr := ⟨.var⟩

scoped notation "Seq(" e₁ ", " e₂ ")" => Expr.let_ Binder.anon e₁ e₂
scoped notation "SeqEctx(" e₂ ")" => EctxItem.let_ Binder.anon e₂
scoped notation "Alloc(" e ")" => Expr.allocN (Expr.val (Val.lit (BaseLit.int 1))) e
scoped notation "Free(" e ")" => Expr.freeN (Expr.val (Val.lit (BaseLit.int 1))) e

meta section
open Lean

declare_syntax_cat sl_name
declare_syntax_cat sl_binder
declare_syntax_cat sl_val
declare_syntax_cat sl_exp

syntax:max "sl_name(" sl_name ")" : term
syntax:max "sl_binder(" sl_binder ")" : term
syntax:max "sv(" sl_val ")" : term
syntax:max "sl(" sl_exp ")" : term

syntax:max ident : sl_name
syntax:max str : sl_name
syntax:max "&" term:max : sl_name
syntax:max sl_name : sl_binder
syntax:max "_" : sl_binder

macro_rules
  | `(sl_name($i:ident)) => `(Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false)))
  | `(sl_name($s:str)) => `(Ident.ofString $s)
  | `(sl_name(&$t)) => pure t
  | `(sl_binder(_)) => `(Binder.anon)
  | `(sl_binder(&$t)) => pure t
  | `(sl_binder($i:sl_name)) => `(Binder.named sl_name($i))

syntax:max "&" term:max : sl_val
syntax:max "v(" sl_val ")" : sl_exp
syntax:max "&" term:max : sl_exp
syntax:max ident : sl_exp
syntax:max str : sl_exp
syntax:max "(" sl_exp ")" : sl_exp
syntax:max "(" sl_val ")" : sl_val

syntax:max "#" term:max : sl_val
syntax:max "f#" term:max : sl_val
syntax:max "#" term:max : sl_exp
syntax:max "f#" term:max : sl_exp

macro_rules
  | `(sv(&$t)) => pure t
  | `(sv(($v))) => `(sv($v))
  | `(sv(#())) => `(Val.lit BaseLit.unit)
  | `(sv(#$n:num)) => `(Val.lit (BaseLit.int $n))
  | `(sv(#(-$n:num))) => `(Val.lit (BaseLit.int (-$n)))
  | `(sv(#$l)) => `(Val.lit $l)
  | `(sv(f#$s:str)) => `(Val.lit (.fn (Ident.ofString $s)))
  | `(sv(f#$f)) => `(Val.lit (.fn $f))
  | `(sl(v($v))) => `(Expr.val sv($v))
  | `(sl(&$t)) => pure t
  | `(sl($i:ident)) => `(Expr.var (Ident.ofString $(Syntax.mkStrLit (i.getId.eraseMacroScopes.toString false))))
  | `(sl($s:str)) => `(Expr.var (Ident.ofString $s))
  | `(sl(($e))) => `(sl($e))
  | `(sl(#$l)) => `(Expr.val sv(#$l))
  | `(sl(f#$f)) => `(Expr.val sv(f#$f))

-- The Rocq tuple notation nests to the left in both scopes.
syntax:max "(" sl_exp ", " sl_exp,+ ")" : sl_exp
syntax:max "(" sl_val ", " sl_val,+ ")" : sl_val

macro_rules
  | `(sl(($x, $xs,*))) => do
    let mut pair ← `(sl($x))
    for y in xs.getElems do
      pair ← `(Expr.pair $pair sl($y))
    return pair
  | `(sv(($x, $xs,*))) => do
    let mut pair ← `(sv($x))
    for y in xs.getElems do
      pair ← `(Val.pair $pair sv($y))
    return pair

syntax:max "match: " sl_exp " with " &"InjL" ppSpace sl_binder " => " sl_exp
  " | " &"InjR" ppSpace sl_binder " => " sl_exp " end" : sl_exp
syntax:max "match: " sl_exp " with " &"InjR" ppSpace sl_binder " => " sl_exp
  " | " &"InjL" ppSpace sl_binder " => " sl_exp " end" : sl_exp

macro_rules
  | `(sl(match: $e with InjL $x => $l | InjR $y => $r end)) =>
    `(Expr.match_ sl($e) sl_binder($x) sl($l) sl_binder($y) sl($r))
  | `(sl(match: $e with InjR $y => $r | InjL $x => $l end)) =>
    `(sl(match: $e with InjL $x => $l | InjR $y => $r end))

syntax:max "(" ")" : sl_val
macro_rules
  | `(sv(())) => `(BaseLit.unit)

syntax:99 "!" sl_exp:99 : sl_exp
syntax:99 "!ˢᶜ" sl_exp:99 : sl_exp
scoped syntax:98 "ref " sl_exp:99 : sl_exp
syntax:75 "-" sl_exp:75 : sl_exp

macro_rules
  | `(sl(!$e)) => `(Expr.load .na1 sl($e))
  | `(sl(!ˢᶜ$e)) => `(Expr.load .sc sl($e))
  | `(sl(ref $e)) => `(Alloc(sl($e)))
  | `(sl(-$e)) => `(Expr.unOp .minus sl($e))

syntax:65 sl_exp:65 " + " sl_exp:66 : sl_exp
syntax:65 sl_exp:65 " +ₗ " sl_exp:66 : sl_exp
syntax:65 sl_exp:65 " - " sl_exp:66 : sl_exp
syntax:70 sl_exp:70 " * " sl_exp:71 : sl_exp
scoped syntax:75 sl_exp:75 " quot " sl_exp:76 : sl_exp
scoped syntax:75 sl_exp:75 " rem " sl_exp:76 : sl_exp
syntax:75 sl_exp:75 " ≪ " sl_exp:76 : sl_exp
syntax:75 sl_exp:75 " ≫ " sl_exp:76 : sl_exp
syntax:50 sl_exp:51 " ≤ " sl_exp:51 : sl_exp
syntax:50 sl_exp:51 " < " sl_exp:51 : sl_exp
syntax:50 sl_exp:51 " = " sl_exp:51 : sl_exp
syntax:50 sl_exp:51 " ≠ " sl_exp:51 : sl_exp

macro_rules
  | `(sl($a + $b)) => `(Expr.binOp .plus sl($a) sl($b))
  | `(sl($a +ₗ $b)) => `(Expr.binOp .offset sl($a) sl($b))
  | `(sl($a - $b)) => `(Expr.binOp .minus sl($a) sl($b))
  | `(sl($a * $b)) => `(Expr.binOp .mult sl($a) sl($b))
  | `(sl($a quot $b)) => `(Expr.binOp .quot sl($a) sl($b))
  | `(sl($a rem $b)) => `(Expr.binOp .rem sl($a) sl($b))
  | `(sl($a ≪ $b)) => `(Expr.binOp .shiftL sl($a) sl($b))
  | `(sl($a ≫ $b)) => `(Expr.binOp .shiftR sl($a) sl($b))
  | `(sl($a ≤ $b)) => `(Expr.binOp .le sl($a) sl($b))
  | `(sl($a < $b)) => `(Expr.binOp .lt sl($a) sl($b))
  | `(sl($a = $b)) => `(Expr.binOp .eq sl($a) sl($b))
  | `(sl($a ≠ $b)) => `(Expr.unOp .neg (Expr.binOp .eq sl($a) sl($b)))

syntax:40 "~" sl_exp:40 : sl_exp
syntax:25 sl_exp:25 " <- " sl_exp:26 : sl_exp
syntax:25 sl_exp:25 " <-ˢᶜ " sl_exp:26 : sl_exp
syntax:max "while: " sl_exp " do " sl_exp " od" : sl_exp
syntax:98 "if: " sl_exp " then " sl_exp " else " sl_exp : sl_exp
syntax:98 "λ: " sl_name ", " sl_exp : sl_exp
syntax:98 "let: " sl_binder " := " sl_exp " in " sl_exp : sl_exp
syntax:15 sl_exp:16 " ;; " sl_exp:15 : sl_exp
-- In expr_scope, && shares the level of * and || the level of +.
syntax:70 sl_exp:70 " && " sl_exp:71 : sl_exp
syntax:65 sl_exp:65 " || " sl_exp:66 : sl_exp

macro_rules
  | `(sl(~$e)) => `(Expr.unOp .neg sl($e))
  | `(sl($l <- $e)) => `(Expr.store .na1 sl($l) sl($e))
  | `(sl($l <-ˢᶜ $e)) => `(Expr.store .sc sl($l) sl($e))
  | `(sl(while: $c do $b od)) => `(Expr.while_ sl($c) sl($b))
  | `(sl(if: $c then $a else $b)) => `(Expr.ite sl($c) sl($a) sl($b))
  | `(sl(λ: $x, $e)) => `(((sl_name($x), sl($e)) : Func))
  | `(sl(let: $x := $e in $b)) => `(Expr.let_ sl_binder($x) sl($e) sl($b))
  | `(sl($a ;; $b)) => `(Expr.let_ Binder.anon sl($a) sl($b))
  | `(sl($a && $b)) => `(Expr.ite sl($a) sl($b) (Expr.val (.lit (.bool false))))
  | `(sl($a || $b)) => `(Expr.ite sl($a) (Expr.val (.lit (.bool true))) sl($b))

scoped syntax:max "NONE" : sl_exp
scoped syntax:max "NONEV" : sl_val
scoped syntax:98 "SOME" sl_exp:99 : sl_exp
scoped syntax:100 "SOMEV" sl_val:101 : sl_val
scoped syntax:max "match: " sl_exp " with " "NONE" " => " sl_exp
  " | " "SOME" sl_binder " => " sl_exp " end" : sl_exp
scoped syntax:max "match: " sl_exp " with " "SOME" sl_binder " => " sl_exp
  " | " "NONE" " => " sl_exp " end" : sl_exp

macro_rules
  | `(sl(NONE)) => `(Expr.injL sl(#()))
  | `(sv(NONEV)) => `(Val.injL sv(#()))
  | `(sl(SOME $e)) => `(Expr.injR sl($e))
  | `(sv(SOMEV $v)) => `(Val.injR sv($v))
  | `(sl(match: $e with NONE => $l | SOME $x => $r end)) =>
    `(Expr.match_ sl($e) Binder.anon sl($l) sl_binder($x) sl($r))
  | `(sl(match: $e with SOME $x => $r | NONE => $l end)) =>
    `(sl(match: $e with NONE => $l | SOME $x => $r end))


/-! Printing. Preserve splices for terms that have no object syntax. -/

open Lean.PrettyPrinter

open Lean.PrettyPrinter.Parenthesizer in
@[category_parenthesizer sl_exp]
def parenthesizeExpr : CategoryParenthesizer := fun prec => do
  -- An unrestricted final branch or body can absorb a following operator.
  maybeParenthesize `sl_exp true (fun s => Unhygienic.run `(sl_exp|($(⟨s⟩)))) prec
    (parenthesizeCategoryCore `sl_exp prec)

def asExpr : Term → UnexpandM (TSyntax `sl_exp)
  | `(sl($e)) => pure e
  | t => `(sl_exp|&$t)

def asVal : Term → UnexpandM (TSyntax `sl_val)
  | `(sv($v)) => pure v
  | t => `(sl_val|&$t)

def asBinder : Term → UnexpandM (TSyntax `sl_binder)
  | `(Binder.anon) => `(sl_binder|_)
  | `(<>) => `(sl_binder|_)
  | b@`(Binder.named $i) => do
    match i with
    | `(Ident.ofString $x:str) => `(sl_binder|$x:str)
    | _ => `(sl_binder|&$b)
  | b => `(sl_binder|&$b)

-- Complex host terms need their original expected type. Otherwise a
-- re-parsed addition, for example, would have to produce a BaseLit.
def printTypedLit (ty : Name) (t : Term) : UnexpandM Term :=
  match t with
  | `($i:ident) => `(sv(#$i:ident))
  | `($n:num) => `(sv(#$n:num))
  | `(-$n:num) => `(sv(#(-$n:num)))
  | _ => `(sv(#($t : $(mkIdent ty))))

@[app_unexpander Val.lit]
def printLit : Unexpander
  | `($_ $lit) => do
    match lit with
    | `(BaseLit.unit) => `(sv(#()))
    | `(BaseLit.fn $f) =>
      match f with
      | `(Ident.ofString $s:str) => `(sv(f#$s))
      | _ => `(sv(f#$f))
    | `(BaseLit.int $n) => printTypedLit ``Int n
    | `(BaseLit.bool $b) => printTypedLit ``Bool b
    | `(BaseLit.loc $l) => printTypedLit ``Loc l
    | _ => `(sv(#$lit))
  | _ => throw ()

@[app_unexpander Val.pair]
def printPairVal : Unexpander
  | `($_ $a $b) => do `(sv(($(← asVal a), $(← asVal b))))
  | _ => throw ()

@[app_unexpander Expr.val]
def printVal : Unexpander
  | `($_ sv(#$l)) => `(sl(#$l))
  | `($_ sv(f#$f)) => `(sl(f#$f))
  | `($_ $v) => do `(sl(v($(← asVal v))))
  | _ => throw ()

@[app_unexpander Expr.var]
def printVar : Unexpander
  | `($_ $i) => do
    let `(Ident.ofString $x:str) := i | throw ()
    `(sl($x:str))
  | _ => throw ()

@[app_unexpander Expr.pair]
def printPair : Unexpander
  | `($_ $a $b) => do `(sl(($(← asExpr a), $(← asExpr b))))
  | _ => throw ()

@[app_unexpander Expr.match_]
def printMatch : Unexpander
  | `($_ $e $x $l $y $r) => do
    `(sl(match: $(← asExpr e) with InjL $(← asBinder x) => $(← asExpr l)
         | InjR $(← asBinder y) => $(← asExpr r) end))
  | _ => throw ()

@[app_unexpander Expr.load]
def printLoad : Unexpander
  | `($_ Order.na1 $e) => do `(sl(!$(← asExpr e)))
  | `($_ Order.sc $e) => do `(sl(!ˢᶜ$(← asExpr e)))
  | _ => throw ()

@[app_unexpander Expr.allocN]
def printAlloc : Unexpander
  | `($_ sl(#1) $e) => do `(sl(ref $(← asExpr e)))
  | _ => throw ()

@[app_unexpander Expr.unOp]
def printUnOp : Unexpander
  | `($_ UnOp.minus $e) => do `(sl(-$(← asExpr e)))
  | `($_ UnOp.neg sl($a = $b)) => `(sl($a ≠ $b))
  | `($_ UnOp.neg $e) => do `(sl(~$(← asExpr e)))
  | _ => throw ()

@[app_unexpander Expr.binOp]
def printBinOp : Unexpander
  | `($_ BinOp.plus $a $b) => do `(sl($(← asExpr a) + $(← asExpr b)))
  | `($_ BinOp.offset $a $b) => do `(sl($(← asExpr a) +ₗ $(← asExpr b)))
  | `($_ BinOp.minus $a $b) => do `(sl($(← asExpr a) - $(← asExpr b)))
  | `($_ BinOp.mult $a $b) => do `(sl($(← asExpr a) * $(← asExpr b)))
  | `($_ BinOp.quot $a $b) => do `(sl($(← asExpr a) quot $(← asExpr b)))
  | `($_ BinOp.rem $a $b) => do `(sl($(← asExpr a) rem $(← asExpr b)))
  | `($_ BinOp.shiftL $a $b) => do `(sl($(← asExpr a) ≪ $(← asExpr b)))
  | `($_ BinOp.shiftR $a $b) => do `(sl($(← asExpr a) ≫ $(← asExpr b)))
  | `($_ BinOp.le $a $b) => do `(sl($(← asExpr a) ≤ $(← asExpr b)))
  | `($_ BinOp.lt $a $b) => do `(sl($(← asExpr a) < $(← asExpr b)))
  | `($_ BinOp.eq $a $b) => do `(sl($(← asExpr a) = $(← asExpr b)))
  | _ => throw ()

@[app_unexpander Expr.store]
def printStore : Unexpander
  | `($_ Order.na1 $l $v) => do `(sl($(← asExpr l) <- $(← asExpr v)))
  | `($_ Order.sc $l $v) => do `(sl($(← asExpr l) <-ˢᶜ $(← asExpr v)))
  | _ => throw ()

@[app_unexpander Expr.while_]
def printWhile : Unexpander
  | `($_ $c $b) => do `(sl(while: $(← asExpr c) do $(← asExpr b) od))
  | _ => throw ()

@[app_unexpander Expr.ite]
def printIf : Unexpander
  | `($_ $c $a $b) => do `(sl(if: $(← asExpr c) then $(← asExpr a) else $(← asExpr b)))
  | _ => throw ()

@[app_unexpander Expr.let_]
def printLet : Unexpander
  | `($_ <> $a $b) | `($_ Binder.anon $a $b) => do `(sl($(← asExpr a) ;; $(← asExpr b)))
  | `($_ $x $a $b) => do `(sl(let: $(← asBinder x) := $(← asExpr a) in $(← asExpr b)))
  | _ => throw ()

end

end Simuliris.SimuLang.SimpLang
