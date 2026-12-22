/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/parallel_subst.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.ExprSemantics

-- Adapted upstream from
-- https://gitlab.mpi-sws.org/FP/stacked-borrows/-/blob/master/theories/lang/subst_map.v

/-! Parallel substitution of results, including places, and free variables. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open GMap

@[rocq_alias simuliris.stacked_borrows.parallel_subst.expr_ind]
theorem expr_ind (P : Expr → Prop)
    (val : ∀ v, P (.val v))
    (var : ∀ x, P (.var x))
    (call : ∀ e₁ e₂, P e₁ → P e₂ → P (.call e₁ e₂))
    (initCall : P .initCall)
    (endCall : ∀ e, P e → P (.endCall e))
    (place : ∀ l tg ty, P (.place l tg ty))
    (binOp : ∀ op e₁ e₂, P e₁ → P e₂ → P (.binOp op e₁ e₂))
    (proj : ∀ e₁ e₂, P e₁ → P e₂ → P (.proj e₁ e₂))
    (conc : ∀ e₁ e₂, P e₁ → P e₂ → P (.conc e₁ e₂))
    (deref : ∀ e ty, P e → P (.deref e ty))
    (ref : ∀ e, P e → P (.ref e))
    (copy : ∀ e, P e → P (.copy e))
    (write : ∀ e₁ e₂, P e₁ → P e₂ → P (.write e₁ e₂))
    (alloc : ∀ ty, P (.alloc ty))
    (free : ∀ e, P e → P (.free e))
    (retag : ∀ e₁ e₂ pk t rk, P e₁ → P e₂ → P (.retag e₁ e₂ pk t rk))
    (let_ : ∀ b e₁ e₂, P e₁ → P e₂ → P (.let_ b e₁ e₂))
    (case_ : ∀ e el, P e → (∀ x ∈ el, P x) → P (.case_ e el))
    (while_ : ∀ e₁ e₂, P e₁ → P e₂ → P (.while_ e₁ e₂))
    (fork : ∀ e, P e → P (.fork e)) (e : Expr) : P e := by
  refine Expr.rec (motive_1 := P) (motive_2 := fun l => ∀ x ∈ l, P x)
    val var call initCall endCall proj conc binOp place deref ref copy write alloc free retag
    let_ case_ fork while_ ?_ ?_ e
  · intro x hx; contradiction
  · intro a l ha hl x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ha
    · exact hl x h

mutual

def substMap (xs : GMap Ident Result) : Expr → Expr
  | .var y => match xs[y]? with | some v => ofResult v | none => .var y
  | .val v => .val v
  | .let_ x a b => .let_ x (substMap xs a) (substMap (binderDelete x xs) b)
  | .call a b => .call (substMap xs a) (substMap xs b)
  | .initCall => .initCall
  | .endCall e => .endCall (substMap xs e)
  | .place l tg t => .place l tg t
  | .binOp op a b => .binOp op (substMap xs a) (substMap xs b)
  | .proj a b => .proj (substMap xs a) (substMap xs b)
  | .conc a b => .conc (substMap xs a) (substMap xs b)
  | .copy e => .copy (substMap xs e)
  | .write a b => .write (substMap xs a) (substMap xs b)
  | .alloc t => .alloc t
  | .free e => .free (substMap xs e)
  | .deref e t => .deref (substMap xs e) t
  | .ref e => .ref (substMap xs e)
  | .retag a b pk t k => .retag (substMap xs a) (substMap xs b) pk t k
  | .case_ e el => .case_ (substMap xs e) (substMapList xs el)
  | .while_ a b => .while_ (substMap xs a) (substMap xs b)
  | .fork e => .fork (substMap xs e)

def substMapList (xs : GMap Ident Result) : List Expr → List Expr
  | [] => []
  | e :: el => substMap xs e :: substMapList xs el

end

attribute [rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map] substMap

theorem substMapList_eq_map (xs : GMap Ident Result) (el : List Expr) :
    substMapList xs el = el.map (substMap xs) := by
  induction el with
  | nil => rfl
  | cons _ _ ih => rw [substMapList, List.map_cons, ih]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_empty]
theorem substMap_empty (e : Expr) : substMap ∅ e = e := by
  induction e using expr_ind <;> simp only [substMap, *] <;> try rfl
  case let_ => simp_all
  case case_ e el _ hall =>
    congr 1
    induction el with
    | nil => rfl
    | cons x el ih =>
      rw [substMapList, hall x List.mem_cons_self, ih (fun y hy => hall _ (List.mem_cons_of_mem _ hy))]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_subst]
theorem substMap_subst (map : GMap Ident Result) (x : Ident) (r : Result) (e : Expr) :
    substMap map (subst x r e) = substMap (map.insert x r) e := by
  induction e using expr_ind generalizing x r map <;> simp only [subst, substMap, *] <;> try rfl
  case var y =>
    by_cases h : y = x
    · subst y
      cases r <;> simp [substMap, ofResult]
    · rw [ite_eq_right h, substMap, lookup_insert_ne h]
  case let_ b a e _ ih =>
    split
    · rename_i h
      rw [binderDelete_insert _ _ _ _ (Ne.symm h), ih]
    · rename_i h
      simp at h
      subst_vars
      simp [binderDelete]
  case case_ e el _ hall =>
    congr 1
    induction el with
    | nil => rfl
    | cons a el ih =>
      rw [substList, substMapList, substMapList, hall _ List.mem_cons_self,
        ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_subst_map]
theorem subst_substMap (x : Ident) (r : Result) (map : GMap Ident Result) (e : Expr) :
    subst x r (substMap (map.erase x) e) = substMap (map.insert x r) e := by
  induction e using expr_ind generalizing map r x <;> simp only [substMap, subst, *] <;> try rfl
  case var y =>
    by_cases h : x = y
    · subst y
      simp [subst]
    · rw [lookup_erase_ne (Ne.symm h), lookup_insert_ne (Ne.symm h)]
      cases map[y]? with
      | some r' => cases r' <;> rfl
      | none => simp [subst, Ne.symm h]
  case let_ b a e _ ih =>
    split
    · rename_i h
      rw [binderDelete_insert _ _ _ _ (Ne.symm h), binderDelete_erase, ih]
    · rename_i h
      simp at h
      subst_vars
      simp [binderDelete]
  case case_ e el _ hall =>
    congr 1
    induction el with
    | nil => rfl
    | cons a el ih =>
      rw [substMapList, substList, substMapList, hall _ List.mem_cons_self,
        ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_singleton]
theorem substMap_singleton (x : Ident) (r : Result) (e : Expr) :
    substMap ((∅ : GMap Ident Result).insert x r) e = subst x r e := by
  rw [← substMap_subst, substMap_empty]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst'_subst_map]
theorem subst'_substMap (b : Binder) (r : Result) (map : GMap Ident Result) (e : Expr) :
    subst' b r (substMap (binderDelete b map) e) = substMap (binderInsert b r map) e := by
  cases b with
  | anon => rfl
  | named x => exact subst_substMap x r map e

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_subst_map]
theorem substMap_substMap (xs ys : GMap Ident Result) (e : Expr) :
    substMap xs (substMap ys e) = substMap (ys ∪ₘ xs) e := by
  induction ys using GMap.inductionOn generalizing e with
  | empty => rw [union_empty_left, substMap_empty]
  | insert x v ys _ ih =>
    rw [insert_union, ← substMap_subst (ys ∪ₘ xs), ← ih, substMap_subst]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_of_result]
theorem substMap_ofResult (map : GMap Ident Result) (r : Result) :
    substMap map (ofResult r) = ofResult r := by cases r <;> rfl

@[rocq_alias simuliris.stacked_borrows.parallel_subst.binder_to_ctx]
def freeVars.binderToCtx : Binder → GSet Ident
  | .named s => {s}
  | .anon => ∅

open freeVars
open Iris.Std (LawfulSet)

mutual

def freeVars : Expr → GSet Ident
  | .val _ => ∅
  | .var x => {x}
  | .let_ x a b => freeVars a ∪ (freeVars b \ binderToCtx x)
  | .initCall | .place .. | .alloc _ => ∅
  | .fork e | .copy e | .free e | .deref e _ | .ref e | .endCall e => freeVars e
  | .call a b | .while_ a b | .binOp _ a b | .proj a b | .conc a b | .write a b
  | .retag a b _ _ _ => freeVars a ∪ freeVars b
  | .case_ e el => freeVars e ∪ freeVarsList el

def freeVarsList : List Expr → GSet Ident
  | [] => ∅
  | e :: el => freeVarsList el ∪ freeVars e

end

attribute [rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars] freeVars

theorem freeVarsList_eq_foldr (el : List Expr) :
    freeVarsList el = el.foldr (fun ei s => s ∪ freeVars ei) ∅ := by
  induction el with
  | nil => rfl
  | cons _ _ ih => rw [freeVarsList, List.foldr_cons, ih]

@[rocq_alias simuliris.stacked_borrows.parallel_subst.binder_delete_eq]
protected theorem binderDelete_eq (x : Ident) (y : Binder) (xs₁ xs₂ : GMap Ident Result)
    (h : match y with
      | .named s => s ≠ x → xs₁[x]? = xs₂[x]?
      | .anon => xs₁[x]? = xs₂[x]?) :
    (binderDelete y xs₁)[x]? = (binderDelete y xs₂)[x]? := by
  cases y with
  | anon => exact h
  | named s =>
    by_cases he : s = x
    · subst s
      simp [binderDelete]
    · simp only [binderDelete, lookup_erase_ne (Ne.symm he)]
      exact h he

@[rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars_case_1]
theorem freeVars_case_1 (e : Expr) (el : List Expr) :
    freeVars e ⊆ freeVars (.case_ e el) := by
  rw [freeVars]
  exact fun _ hx => LawfulSet.mem_union.mpr (.inl hx)

@[rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars_case_2]
theorem freeVars_case_2 (e : Expr) (el : List Expr) (e' : Expr) (h : e' ∈ el) :
    freeVars e' ⊆ freeVars (.case_ e el) := by
  induction el generalizing e' with
  | nil => contradiction
  | cons a el ih =>
    intro x hx
    rw [freeVars, freeVarsList]
    rcases List.mem_cons.mp h with rfl | hin
    · exact LawfulSet.mem_union.mpr (.inr (LawfulSet.mem_union.mpr (.inr hx)))
    · have := ih _ hin x hx
      rw [freeVars] at this
      exact LawfulSet.mem_union.mpr ((LawfulSet.mem_union.mp this).imp_right
        fun he => LawfulSet.mem_union.mpr (.inl he))

@[rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars_result]
theorem freeVars_result (r : Result) : freeVars (ofResult r) = ∅ := by cases r <;> rfl

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_free_vars]
theorem substMap_freeVars (xs₁ xs₂ : GMap Ident Result) (e : Expr)
    (he : ∀ x, x ∈ freeVars e → xs₁[x]? = xs₂[x]?) :
    substMap xs₁ e = substMap xs₂ e := by
  induction e using expr_ind generalizing xs₁ xs₂ <;>
    simp only [substMap, freeVars] at * <;> try rfl
  case var x => rw [he x (LawfulSet.mem_singleton.mpr rfl)]
  case case_ e el ih hall =>
    congr 1
    · exact ih _ _ fun x hx => he x (LawfulSet.mem_union.mpr (.inl hx))
    · induction el with
      | nil => rfl
      | cons a el ih' =>
        rw [substMapList, substMapList]
        congr 1
        · apply hall a List.mem_cons_self
          intro x hx
          apply he
          rw [freeVarsList]
          exact LawfulSet.mem_union.mpr (.inr (LawfulSet.mem_union.mpr (.inr hx)))
        · apply ih' (fun u hu => hall _ (List.mem_cons_of_mem _ hu))
          intro x hx
          apply he
          rw [freeVarsList]
          exact LawfulSet.mem_union.mpr ((LawfulSet.mem_union.mp hx).imp_right
            fun h => LawfulSet.mem_union.mpr (.inl h))
  all_goals congr 1 <;> apply_assumption <;> intro z hz
  all_goals
    first
    | apply StackedBorrows.binderDelete_eq
      split <;> (try intro hne) <;> apply he <;>
        simp only [LawfulSet.mem_union, LawfulSet.mem_diff, binderToCtx,
          LawfulSet.mem_singleton, LawfulSet.mem_empty] <;> grind only
    | apply he
      first | exact hz | simp only [LawfulSet.mem_union]; grind only

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_map_closed]
theorem substMap_closed (xs : GMap Ident Result) (e : Expr) (h : freeVars e = ∅) :
    substMap xs e = e := by
  apply Eq.trans _ (substMap_empty e)
  apply substMap_freeVars
  rw [h]
  exact fun _ hx => (LawfulSet.mem_empty hx).elim

@[rocq_alias simuliris.stacked_borrows.parallel_subst.subst_free_vars]
theorem subst_freeVars (x : Ident) (r : Result) (e : Expr) (h : x ∉ freeVars e) :
    subst x r e = e := by
  rw [← substMap_empty (subst x r e), substMap_subst]
  apply Eq.trans _ (substMap_empty e)
  apply substMap_freeVars
  intro y hy
  exact lookup_insert_ne (fun he => h (he ▸ hy))

@[rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars_subst]
theorem freeVars_subst (x : Ident) (r : Result) (e : Expr) :
    freeVars (subst x r e) = freeVars e \ {x} := by
  induction e using expr_ind <;> simp only [subst, freeVars, *]
  case' var => cases r <;> dsimp only [ofResult]
  case case_ e el _ hall =>
    have hd (s t : GSet Ident) : (s ∪ t) \ {x} = (s \ {x}) ∪ (t \ {x}) := by
      apply LawfulSet.ext
      intro y
      simp only [LawfulSet.mem_union, LawfulSet.mem_diff, or_and_right]
    rw [hd]
    congr 1
    induction el with
    | nil =>
      apply LawfulSet.ext
      intro y
      simp [substList, freeVarsList, LawfulSet.mem_diff]
    | cons a el ih =>
      rw [substList, freeVarsList, freeVarsList, hd, hall a List.mem_cons_self,
        ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]
  all_goals
    repeat' split
    all_goals
      try simp only [ne_eq, Decidable.not_not] at *
      subst_vars
      apply LawfulSet.ext
      intro y
      simp only [freeVars, LawfulSet.mem_union, LawfulSet.mem_diff,
        LawfulSet.mem_singleton, LawfulSet.mem_empty, binderToCtx, *]
      grind only

@[rocq_alias simuliris.stacked_borrows.parallel_subst.free_vars_subst_map]
theorem freeVars_substMap (xs : GMap Ident Result) (e : Expr) :
    freeVars (substMap xs e) = freeVars e \ dom xs := by
  induction xs using GMap.inductionOn with
  | empty =>
    rw [substMap_empty]
    apply LawfulSet.ext
    intro x
    simp
  | insert x v xs hx ih =>
    rw [← subst_substMap, erase_eq_self hx, freeVars_subst, ih]
    apply LawfulSet.ext
    intro y
    by_cases he : y = x
    · subst y
      simp [LawfulSet.mem_diff]
    · simp [LawfulSet.mem_diff, Ne.symm he, lookup_insert_ne he]

end Simuliris.StackedBorrows
