/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/helpers.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMapDom
public import Simuliris.Std.ListMisc
public import Simuliris.Std.SqSubsetEq
public import Simuliris.Std.Countable

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/

/-! Domain, order and list lemmas used by Stacked Borrows. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open GMap Stdpp

section Maps
variable {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
variable {A B C : Type _}

@[rocq_alias simuliris.stacked_borrows.helpers.foldr_gmap_insert_dom]
theorem foldr_gmap_insert_dom (ma : GMap K A) (mb : GMap K B) (a : A) (b : B)
    (cs : List C) (f : C → K) (h : dom ma = dom mb) :
    dom (cs.foldr (fun c m => m.insert (f c) a) ma) =
    dom (cs.foldr (fun c m => m.insert (f c) b) mb) := by
  induction cs with
  | nil => exact h
  | cons c cs ih => rw [List.foldr_cons, List.foldr_cons, dom_insert, dom_insert, ih]

@[rocq_alias simuliris.stacked_borrows.helpers.foldr_gmap_insert_lookup]
theorem foldr_gmap_insert_lookup (ma : GMap K A) (a ka : A) (cs : List C) (f : C → K)
    (k : K) (h : (cs.foldr (fun c m => m.insert (f c) a) ma)[k]? = some ka) :
    ka = a ∨ ma[k]? = some ka := by
  induction cs with
  | nil => exact .inr h
  | cons c cs ih =>
    rw [List.foldr_cons] at h
    by_cases he : k = f c
    · subst k
      rw [Std.ExtTreeMap.getElem?_insert_self] at h
      exact .inl (Option.some.inj h.symm)
    · rw [lookup_insert_ne he] at h
      exact ih h

@[rocq_alias simuliris.stacked_borrows.helpers.foldr_gmap_insert_lookup_neq]
theorem foldr_gmap_insert_lookup_neq (ma : GMap K A) (a ka : A) (cs : List C) (f : C → K)
    (k : K) (hne : ka ≠ a)
    (h : (cs.foldr (fun c m => m.insert (f c) a) ma)[k]? = some ka) : ma[k]? = some ka :=
  (foldr_gmap_insert_lookup ma a ka cs f k h).resolve_left hne

@[rocq_alias simuliris.stacked_borrows.helpers.foldr_gmap_delete_lookup]
theorem foldr_gmap_delete_lookup (ma : GMap K A) (ka : A) (cs : List C) (f : C → K)
    (k : K) (h : (cs.foldr (fun c m => m.erase (f c)) ma)[k]? = some ka) : ma[k]? = some ka := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    rw [List.foldr_cons] at h
    by_cases he : k = f c
    · subst k
      simp at h
    · rw [lookup_erase_ne he] at h
      exact ih h

@[rocq_alias simuliris.stacked_borrows.helpers.foldr_gmap_delete_dom]
theorem foldr_gmap_delete_dom (ma : GMap K A) (mb : GMap K B) (cs : List C)
    (f : C → K) (h : dom ma = dom mb) :
    dom (cs.foldr (fun c m => m.erase (f c)) ma) =
    dom (cs.foldr (fun c m => m.erase (f c)) mb) := by
  induction cs with
  | nil => exact h
  | cons c cs ih => rw [List.foldr_cons, List.foldr_cons, dom_erase, dom_erase, ih]

end Maps

open Iris.Std in
@[rocq_alias simuliris.stacked_borrows.helpers.dom_map_insert_is_Some]
theorem dom_map_insert_isSome {K : Type _} {M : Type _ → Type _} {D : Type _}
    [LawfulFiniteMap M K] [LawfulSet D K] [DecidableEq K] {A : Type _}
    (m : M A) (i : K) (x : A) (h : (get? m i).isSome) :
    (FiniteMap.dom_set (insert m i x) : D) = FiniteMap.dom_set m := by
  apply LawfulSet.ext
  intro j
  rw [LawfulFiniteMap.mem_dom_set, LawfulFiniteMap.mem_dom_set, LawfulPartialMap.get?_insert]
  by_cases he : i = j
  · subst j
    simp [h]
  · simp [he]

@[rocq_alias simuliris.stacked_borrows.helpers.foldl_fun_ext]
theorem foldl_fun_ext {A B : Type _} (f g : A → B → A) (a : A) (lb : List B)
    (h : ∀ a b, b ∈ lb → f a b = g a b) : lb.foldl f a = lb.foldl g a := by
  induction lb generalizing a with
  | nil => rfl
  | cons b lb ih =>
    rw [List.foldl_cons, List.foldl_cons, h _ _ List.mem_cons_self]
    exact ih _ fun u v hv => h u v (List.mem_cons_of_mem _ hv)

@[rocq_alias simuliris.stacked_borrows.helpers.foldl_fmap_shift_init]
theorem foldl_fmap_shift_init {A B : Type _} (f : A → B → A) (g : A → A) (a : A)
    (lb : List B) (h : ∀ a b, b ∈ lb → f (g a) b = g (f a b)) :
    g (lb.foldl f a) = lb.foldl f (g a) := by
  induction lb generalizing a with
  | nil => rfl
  | cons b lb ih =>
    rw [List.foldl_cons, List.foldl_cons, h _ _ List.mem_cons_self]
    exact ih _ fun u v hv => h u v (List.mem_cons_of_mem _ hv)

section Order
variable {A : Type _} [SqSubsetEq A]

@[rocq_alias simuliris.stacked_borrows.helpers.option_sqsubseteq]
instance option_sqsubseteq : SqSubsetEq (Option A) where
  sqsubseteq
    | none, _ => True
    | some _, none => False
    | some x, some y => x ⊑ y

local instance : LE (Option A) := sqLE _

@[rocq_alias simuliris.stacked_borrows.helpers.option_sqsubseteq_preorder]
instance option_sqsubseteq_preorder [h : @Std.IsPreorder A (sqLE A)] :
    @Std.IsPreorder (Option A) (sqLE (Option A)) where
  le_refl
    | none => trivial
    | some x => @Std.IsPreorder.le_refl A (sqLE A) h x
  le_trans
    | none, _, _, _, _ => trivial
    | some _, none, _, h₁, _ => False.elim h₁
    | some _, some _, none, _, h₂ => False.elim h₂
    | some x, some y, some z, h₁, h₂ => @Std.IsPreorder.le_trans A (sqLE A) h x y z h₁ h₂

@[rocq_alias simuliris.stacked_borrows.helpers.option_sqsubseteq_antisymm]
instance option_sqsubseteq_antisymm [Std.Antisymm (@sqsubseteq A _)] :
    Std.Antisymm (@sqsubseteq (Option A) _) where
  antisymm
    | none, none, _, _ => rfl
    | some _, none, h₁, _ => False.elim h₁
    | none, some _, _, h₂ => False.elim h₂
    | some x, some y, h₁, h₂ =>
      congrArg some (Std.Antisymm.antisymm (r := sqsubseteq) x y h₁ h₂)

@[rocq_alias simuliris.stacked_borrows.helpers.option_sqsubseteq_po]
instance option_sqsubseteq_po [h : @Std.IsPartialOrder A (sqLE A)] :
    @Std.IsPartialOrder (Option A) (sqLE (Option A)) where
  le_antisymm := by
    letI : Std.Antisymm (@sqsubseteq A _) := ⟨@Std.IsPartialOrder.le_antisymm A (sqLE A) h⟩
    exact Std.Antisymm.antisymm (r := sqsubseteq)

@[rocq_alias simuliris.stacked_borrows.helpers.nat_sqsubseteq]
instance nat_sqsubseteq : SqSubsetEq Nat := ⟨Nat.le⟩

@[rocq_alias simuliris.stacked_borrows.helpers.nat_sqsubseteq_po]
instance nat_sqsubseteq_po : @Std.IsPartialOrder Nat (sqLE Nat) :=
  inferInstanceAs (Std.IsPartialOrder Nat)

end Order

section Lists
variable {A B C : Type _}

@[rocq_alias simuliris.stacked_borrows.helpers.elem_of_list_suffix_proper]
theorem elem_of_list_suffix_proper (x : A) {l₁ l₂ : List A} (h : l₁ <:+ l₂) :
    x ∈ l₁ → x ∈ l₂ := by
  obtain ⟨s, rfl⟩ := h
  exact fun hx => List.mem_append.mpr (.inr hx)

@[rocq_alias simuliris.stacked_borrows.helpers.elem_of_list_sublist_proper]
theorem elem_of_list_sublist_proper (x : A) {l₁ l₂ : List A} (h : l₁.Sublist l₂) :
    x ∈ l₁ → x ∈ l₂ := by
  induction h with
  | slnil => exact id
  | cons a _ ih => exact fun hx => List.mem_cons_of_mem a (ih hx)
  | cons_cons a _ ih => exact fun hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih)

@[rocq_alias simuliris.stacked_borrows.helpers.list_find_None_inv]
theorem list_find_none_inv (P : A → Prop) [DecidablePred P] (l : List A)
    (h : ∀ x ∈ l, ¬ P x) : listFind P l = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [listFind, ite_eq_right (h x List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    rfl

@[rocq_alias simuliris.stacked_borrows.helpers.list_find_Some_not_earlier]
theorem list_find_some_not_earlier (P : A → Prop) [DecidablePred P] (l : List A) (i : Nat)
    (x : A) : listFind P l = some (i, x) ↔
    l[i]? = some x ∧ P x ∧ ∀ j y, j < i → l[j]? = some y → ¬ P y := by
  induction l generalizing i x with
  | nil => simp [listFind]
  | cons a l ih =>
    rw [listFind]
    split
    next hp =>
      constructor
      · rintro h
        cases h
        exact ⟨rfl, hp, fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
      · rintro ⟨hx, _, h⟩
        cases i with
        | zero => cases hx; rfl
        | succ i => exact (h 0 a (Nat.zero_lt_succ i) rfl hp).elim
    next hp =>
      constructor
      · intro h
        obtain ⟨⟨k, b⟩, he, hkb⟩ := Option.map_eq_some_iff.mp h
        cases hkb
        obtain ⟨hb, pb, h'⟩ := (ih k b).mp he
        refine ⟨hb, pb, ?_⟩
        rintro (_|j) y hj hy
        · cases hy
          exact hp
        · exact h' j y (Nat.lt_of_succ_lt_succ hj) hy
      · rintro ⟨hx, px, h⟩
        cases i with
        | zero => cases hx; exact (hp px).elim
        | succ i =>
          rw [(ih i x).mpr ⟨hx, px, fun j y hj => h (j+1) y (Nat.succ_lt_succ hj)⟩]
          rfl

@[rocq_alias simuliris.stacked_borrows.helpers.list_subseteq_nil_sublist]
theorem list_subseteq_nil_sublist (x : List A) (h : x ⊆ []) : x.Sublist [] := by
  cases x with
  | nil => exact .slnil
  | cons a _ => exact (List.not_mem_nil (h (List.mem_cons_self (a := a)))).elim

@[rocq_alias simuliris.stacked_borrows.helpers.list_subseteq_nil_inv]
theorem list_subseteq_nil_inv (x : List A) (h : x ⊆ []) : x = [] :=
  (list_subseteq_nil_sublist x h).eq_of_length_le (List.nil_sublist (l := x)).length_le

@[rocq_alias simuliris.stacked_borrows.helpers.NoDup_sublist]
theorem nodup_sublist (x y : List A) (sub : x.Sublist y) : y.Nodup → x.Nodup := by
  induction sub with
  | slnil => exact id
  | cons _ _ ih => exact fun h => ih (List.nodup_cons.mp h).2
  | cons_cons a sub ih =>
    intro h
    obtain ⟨hni, nd⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun ha => hni (elem_of_list_sublist_proper a sub ha), ih nd⟩

@[rocq_alias simuliris.stacked_borrows.helpers.NoDup_sublist_proper]
theorem nodup_sublist_proper {x y : List A} (h : x.Sublist y) : y.Nodup → x.Nodup :=
  nodup_sublist x y h

@[rocq_alias simuliris.stacked_borrows.helpers.filter_sublist]
theorem filter_sublist (P : A → Prop) [DecidablePred P] (x y : List A) (h : x.Sublist y) :
    (x.filter (fun a => decide (P a))).Sublist (y.filter (fun a => decide (P a))) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    rw [List.filter_cons]
    split
    · exact .cons a ih
    · exact ih
  | cons_cons a _ ih =>
    rw [List.filter_cons, List.filter_cons]
    split
    · exact .cons_cons a ih
    · exact ih

@[rocq_alias simuliris.stacked_borrows.helpers.filter_app]
theorem filter_app (P : A → Prop) [DecidablePred P] (x y : List A) :
    (x ++ y).filter (fun a => decide (P a)) =
      x.filter (fun a => decide (P a)) ++ y.filter (fun a => decide (P a)) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.cons_append, List.filter_cons, List.filter_cons, ih]
    split <;> rfl

@[rocq_alias simuliris.stacked_borrows.helpers.reserve_lookup]
theorem reserve_lookup (l : List A) (i : Nat) (a : A) (h : l[i]? = some a) :
    ∃ j, l.reverse[j]? = some a ∧ i + j + 1 = l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    rw [List.reverse_cons, List.length_cons]
    cases i with
    | zero =>
      cases h
      refine ⟨l.length, ?_, by omega⟩
      rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
      rfl
    | succ i =>
      obtain ⟨j, hj, he⟩ := ih i h
      refine ⟨j, ?_, by omega⟩
      rwa [List.getElem?_append_left (by rw [List.length_reverse]; omega)]

@[rocq_alias simuliris.stacked_borrows.helpers.list_find_fmap]
theorem list_find_fmap (P : A → Prop) [DecidablePred P] (f : B → A) (l : List B) :
    listFind P (l.map f) = (listFind (fun b => P (f b)) l).map (Prod.map id f) := by
  induction l with
  | nil => rfl
  | cons x y ih =>
    simp only [List.map_cons, listFind]
    split
    · rfl
    · rw [ih]
      cases listFind (fun b => P (f b)) y <;> rfl

@[rocq_alias simuliris.stacked_borrows.helpers.list_find_proper]
theorem list_find_proper (P Q : A → Prop) [DecidablePred P] [DecidablePred Q] (l : List A)
    (h : ∀ x, P x ↔ Q x) : listFind P l = listFind Q l := by
  induction l with
  | nil => rfl
  | cons x y ih =>
    simp only [listFind, ih]
    by_cases hp : P x
    · rw [ite_eq_left hp, ite_eq_left ((h x).mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt (h x).mpr hp)]

@[rocq_alias simuliris.stacked_borrows.helpers.list_fmap_omap]
theorem list_fmap_omap (f : A → Option B) (g : B → C) (l : List A) :
    (l.filterMap f).map g = l.filterMap (fun x => (f x).map g) := by
  induction l with
  | nil => rfl
  | cons x y ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f x <;> simp [ih]

@[rocq_alias simuliris.stacked_borrows.helpers.omap_ext']
theorem omap_ext' (f : A → Option C) (g : B → Option C) (l₁ : List A) (l₂ : List B)
    (h : List.Forall₂ (fun a b => f a = g b) l₁ l₂) :
    l₁.filterMap f = l₂.filterMap g := by
  induction h with
  | nil => rfl
  | @cons x y l l' hfg _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons, hfg, ih]

@[rocq_alias simuliris.stacked_borrows.helpers.repeat_lookup_lt_length]
theorem repeat_lookup_lt_length (a : A) (n : Nat) (i : Nat) (h : i < n) :
    (List.replicate n a)[i]? = some a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

end Lists
end Simuliris.StackedBorrows
