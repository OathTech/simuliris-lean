module

import Simuliris.TreeBorrows.Tactics
import Simuliris.SimuLang.Tactics

namespace Simuliris.TreeBorrows.Test
open BorLang

private def namedResult (v : Result) := ofResult v
private def namedCall (a : Expr) (v : Result) := Expr.call (.copy a) (namedResult v)

example (a : Expr) (v : Result) :
    ∃ k, fill k a = .call (.copy a) (ofResult v) ∧ k = [.copy, .callL v] := by
  reshape_expr (namedCall a v) with K t =>
    exact ⟨K, rfl, rfl⟩

example (l : Loc) (tg : Tag) (ty : Nat) (a : Expr) :
    ∃ k, fill k a = .write (.ref a) (.place l tg ty) ∧ k = [.ref, .writeL (.place l tg ty)] := by
  reshape_expr (Expr.write (.ref a) (.place l tg ty)) with K t =>
    exact ⟨K, rfl, rfl⟩

example (a : Expr) (v : Value) :
    ∃ k e, fill k e = .conc a (.val v) ∧ k = [.concR a] := by
  reshape_expr (Expr.conc a (.val v)) with K t =>
    exact ⟨K, t, rfl, rfl⟩

example (e : Expr) : e = e := by
  fail_if_success
    reshape_expr (Expr.fork e) with K t =>
      exact (rfl : t = e)
  rfl

example (P : Prog) (σ σ' : State) (a b : Int) (t : Expr) (ts : List Expr)
    (h : BaseStep P (.binOp .add tb(#[a]) tb(#[b])) σ t σ' ts) : t = tb(#[.int (a+b)]) := by
  inv_base_step

example (P : Prog) (σ σ' : State) (t : Expr) (ts : List Expr)
    (h : BaseStep P .initCall σ t σ' ts) : t = tb(#[.callId σ.snc]) := by
  inv_base_step

example (P : Prog) (σ : State) (a b : Int) :
    BaseReducible (Λ := borLang) P (.binOp .add tb(#[a]) tb(#[b])) σ ∧ True := by
  constructor
  solve_base_step
  trivial

-- Inversion computes the coercion on constructors and retains it on variables.
example (l : Loc) (t : Tag) (sz : Nat) (v : Value)
    (h : ofResult (.place l t sz) = Expr.val v) : False := by
  inv_base_step

example (v w : Value) (h : ofResult (.val v) = Expr.val w) : v = w := by
  inv_base_step

example (e : Expr) (r : Result) (h : toVal (Λ := borLang) e = some r) : ofResult r = e := by
  inv_base_step

-- The proof of the classification is still used after inversion. Process it once.
example (e : Nat → Expr) (v : Result) (h : toVal (Λ := borLang) (e 0) = some v)
    (P : toVal (Λ := borLang) (e 0) = some v → Prop) (_hp : P h) :
    ∃ w, ofResult w = e 0 := by
  inv_base_step
  exact ⟨v, by assumption⟩

example (P : Prog) (e e' : Expr) (σ σ' : State) (ts : List Expr)
    (h : BaseStep P e σ e' σ' ts) : toResult e = none := by
  inv_base_step
  exact result_base_stuck P _ _ _ _ _ h

example (v : Value) (r : Result) (h : Expr.val v = ofVal (Λ := borLang) r) :
    r = .val v := by
  inv_base_step

-- The right-hand result and the retag carry independent sizes.
example (a : Expr) (l : Loc) (tg : Tag) (t u : Nat) (pk : PointerKind) (im : InteriorMut) (k : RetagKind) :
    ∃ c, fill c a = .retag a (.place l tg t) pk im u k ∧
      c = [.retagL (.place l tg t) pk im u k] := by
  reshape_expr (Expr.retag a (.place l tg t) pk im u k) with K e =>
    exact ⟨K, rfl, rfl⟩

example (a : Expr) (l : Loc) (tg : Tag) :
    ∃ c e, fill c e = .retag a (.place l tg 1) .box .tyFrz 2 .default ∧
      c = [.retagR a .box .tyFrz 2 .default] := by
  reshape_expr (Expr.retag a (.place l tg 1) .box .tyFrz 2 .default) with K t =>
    exact ⟨K, t, rfl, rfl⟩

end Simuliris.TreeBorrows.Test
