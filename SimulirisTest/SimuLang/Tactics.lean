module

import Simuliris.SimuLang.Tactics

namespace Simuliris.SimuLang.Test
open SimpLang

-- The right child is still considered after failure on a left value.
example (v w : Val) : ∃ K e, fill K e = .pair (.val v) (.val w) ∧ K = [.pairR (.val v)] := by
  reshape_expr (Expr.pair (.val v) (.val w)) with K t =>
    exact ⟨K, t, rfl, rfl⟩

private def namedResult (v : Val) := Expr.val v
private def namedCall (a : Expr) (v : Val) := Expr.call (.fst a) (namedResult v)

example (e : Expr) (v : Val) :
    ∃ K, fill K e = .call (.fst e) (.val v) ∧ K = [.fst, .callL v] := by
  reshape_expr (namedCall e v) with K t =>
    exact ⟨K, rfl, rfl⟩

example (P : SimpLang.Prog) (v w : Val) (σ σ' : State) (t : Expr) (ts : List Expr)
    (h : BaseStep P (.pair (.val v) (.val w)) σ t σ' ts) : t = .val (.pair v w) := by
  inv_base_step

-- A second lookup from the step must agree on the reader count and value.
example (P : SimpLang.Prog) (l : Loc) (v : Val) (σ σ' : State) (t : Expr) (ts : List Expr)
    (n : Nat) (hl : σ.heap[l]? = some (.read n, v))
    (h : BaseStep P (.load .na1 sl(#l)) σ t σ' ts) :
    σ' = stateUpdHeap (·.insert l (.read (n + 1), v)) σ := by
  inv_base_step

example (e : Expr) (v : Val) (h : SimpLang.toVal e = some v) : e = .val v := by
  inv_base_step

-- The proof of the classification is still used after inversion. Process it once.
example (e : Nat → Expr) (v : Val) (h : SimpLang.toVal (e 0) = some v)
    (P : SimpLang.toVal (e 0) = some v → Prop) (_hp : P h) :
    ∃ w, Expr.val w = e 0 := by
  inv_base_step
  exact ⟨v, by assumption⟩

example (P : SimpLang.Prog) (v w : Val) (σ : State) :
    BaseReducible (Λ := simpLang) P (.pair (.val v) (.val w)) σ ∧ True := by
  constructor
  solve_base_step
  trivial

example (P : SimpLang.Prog) (v : Val) (n : Int) (σ : State) (hn : 0 < n) (hwf : HeapWf σ) :
    BaseReducible (Λ := simpLang) P (.allocN (.val (.lit (.int n))) (.val v)) σ := by
  solve_base_step

example (v : Val) : SimpLang.applyFunc (Ident.ofString "x", sl(let: x := x in x)) v =
    sl(let: x := &v in x) := by
  simpl_subst

example (e : Expr) (x : Ident) (v : Val)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [])
    (_ : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x]) :
    SimpLang.subst x v e = e := by
  simpl_subst

example (e : Expr) (x : Ident) (v : Val) (h : SimpLang.freeVars e = ∅) :
    SimpLang.subst x v e = e := by
  simpl_subst

example (e : Expr) (x : Ident) (v : Val) (h : SimpLang.freeVars e ⊆ ∅) :
    SimpLang.subst x v e = e := by
  simpl_subst

example (e : Expr) (x : Ident) (v : Val) (h : ∅ = simpLang.freeVars e) :
    SimpLang.subst x v e = e ∧ SimpLang.freeVars (.fork e) = ∅ := by
  constructor
  · simpl_subst
  · solve_is_closed

example (e : Expr) (x : Ident) (v : Val) :
    SimpLang.subst x v e = SimpLang.substMap ((∅ : GMap Ident Val).insert x v) e := by
  simpl_subst

example : SimpLang.freeVars sl(let: x := #1 in x + x) = ∅ := by
  solve_is_closed

example (v : Val) : simpLang.freeVars (.val v) = ∅ := by
  solve_is_closed

example (e : Expr) (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList []) :
    SimpLang.freeVars (.fork e) = ∅ := by
  solve_is_closed

-- The stronger bound works in either order and inside another expression.
example (e : Expr) (x : Ident)
    (_ : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x])
    (h' : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList []) :
    SimpLang.freeVars e = ∅ := by
  solve_is_closed

example (e : Expr) (x : Ident)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [])
    (_ : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x]) :
    SimpLang.freeVars (.fork e) = ∅ := by
  solve_is_closed

example (e : Expr) (x y : Ident)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x])
    (_ : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [y]) :
    SimpLang.freeVars (.let_ (.named x) (.val (.lit .unit)) e) = ∅ := by
  solve_is_closed

example (e : Expr) (h : SimpLang.freeVars e = ∅) :
    SimpLang.freeVars (.fork e) = ∅ := by
  solve_is_closed

-- An upper bound is not itself evidence of closure.
example (e : Expr) (x : Ident)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x]) :
    SimpLang.freeVars (.let_ (.named x) (.val (.lit .unit)) e) = ∅ := by
  fail_if_success have : SimpLang.freeVars e = ∅ := by solve_is_closed
  solve_is_closed

-- A map built from two entries for x still contributes only one key.
example (e : Expr) (v w : Val)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [Ident.ofString "x", Ident.ofString "x"]) :
    SimpLang.freeVars (SimpLang.substMap
      (GMap.listToMap [(Ident.ofString "x", v), (Ident.ofString "x", w)]) e) = ∅ := by
  solve_is_closed

example (e : Expr) (h : SimpLang.freeVars e = ∅) : SimpLang.freeVars e = ∅ := by
  solve_is_closed

example (v w : Val) (e : Expr) :
    SimpLang.subst (Ident.ofString "x") v (SimpLang.subst (Ident.ofString "y") w e) =
      SimpLang.substMap (((∅ : GMap Ident Val).insert (Ident.ofString "y") w).insert
        (Ident.ofString "x") v) e := by
  simpl_subst

example (v w : Val) (e : Expr) :
    SimpLang.subst (Ident.ofString "x") v (SimpLang.subst (Ident.ofString "x") w e) =
      SimpLang.substMap ((∅ : GMap Ident Val).insert (Ident.ofString "x") w) e := by
  simpl_subst

example (v : Val) (e : Expr)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [Ident.ofString "x"]) :
    SimpLang.freeVars sl(let: x := &v in &e) = ∅ := by
  solve_is_closed

example : SimpLang.freeVars sl(match: SOME #() with InjL x => x | InjR y => y end) = ∅ := by
  solve_is_closed

example (e : Expr) (v : Val) (p : Expr → Prop) (hp : p (.pair (.val v) e))
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList []) :
    p (SimpLang.subst (Ident.ofString "x") v sl((x, &e))) := by
  simpl_subst
  exact hp

example : True := by
  fail_if_success
    have bad : SimpLang.freeVars sl(x) = ∅ := by solve_is_closed
  trivial

example (x : Ident) (e : Expr) (v w : Val) :
    SimpLang.subst x v (SimpLang.subst x w e) =
      SimpLang.substMap ((∅ : GMap Ident Val).insert x w) e := by
  simpl_subst

example (x : Ident) (e : Expr) (v w : Val) :
    SimpLang.subst x v (SimpLang.substMap ((∅ : GMap Ident Val).insert x w) e) =
      SimpLang.substMap ((∅ : GMap Ident Val).insert x w) e := by
  simpl_subst

example (v w z : Val) (e : Expr) :
    SimpLang.subst (Ident.ofString "x") v
      (SimpLang.subst (Ident.ofString "y") w (SimpLang.subst (Ident.ofString "z") z e)) =
      SimpLang.substMap ((((∅ : GMap Ident Val).insert (Ident.ofString "z") z).insert
        (Ident.ofString "y") w).insert (Ident.ofString "x") v) e := by
  simpl_subst

example (e : Expr) (v : Val) (x : Ident) :
    SimpLang.subst x v (.let_ (.named x) (.var x) e) = .let_ (.named x) (.val v) e := by
  simpl_subst

example (e : Expr) (v : Val) (x : Ident)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [x]) :
    SimpLang.freeVars (SimpLang.substMap ((∅ : GMap Ident Val).insert x v) e) = ∅ := by
  solve_is_closed

-- Entering an unrelated binder after closing a loop guard with two names.
example (e : Expr) (n i r : Val)
    (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList [Ident.ofString "n", Ident.ofString "i"]) :
    SimpLang.subst (Ident.ofString "r") r (SimpLang.substMap
      (((∅ : GMap Ident Val).insert (Ident.ofString "n") n).insert (Ident.ofString "i") i) e) =
    SimpLang.substMap
      (((∅ : GMap Ident Val).insert (Ident.ofString "n") n).insert (Ident.ofString "i") i) e := by
  simpl_subst

example (v : Val) : SimpLang.freeVars (.val v) = ∅ := by
  fail_if_success
    have bad : SimpLang.freeVars (.val v) = {Ident.ofString "x"} := by solve_is_closed
  solve_is_closed

-- A fork body is a general program context, never an evaluation hole.
example (e : Expr) : e = e := by
  fail_if_success
    reshape_expr (Expr.fork e) with K t =>
      exact (show t = e from rfl)
  rfl

-- A fragment with an upper bound on its names uses multiset inclusion.
example (e : Expr) (h : SimpLang.freeVars e ⊆ Iris.Std.LawfulSet.ofList []) :
    W.isClosed [] (.closedExpr [] e h) = true ∧ W.isClosed [] (.expr e) = false ∧
    W.freeVars (.expr e) = [] := ⟨rfl, rfl, rfl⟩

example (v w : Val) (e : Expr) :
    W.toExpr (.substMap [(Ident.ofString "x", v), (Ident.ofString "x", w)] (.expr e)) =
      SimpLang.subst (Ident.ofString "x") v e := by
  rw [W.toExpr, W.toExpr, GMap.listToMap_cons, GMap.listToMap_cons, GMap.listToMap_nil,
    ← substMap_singleton]
  rfl

#print axioms W.toExpr_subst
#print axioms W.toExpr_combineSubstMap
#print axioms W.toExpr_isClosed_empty
#print axioms GMap.listToMap_append

end Simuliris.SimuLang.Test
