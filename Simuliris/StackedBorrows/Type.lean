/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/type.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Helpers
public import Simuliris.Std.GenTree

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Rust types, their physical layouts and their nested sum and reference fields. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open Stdpp

@[rocq_alias simuliris.stacked_borrows.type.mutability]
inductive Mutability where
  | mutable
  | immutable

attribute [rocq_alias simuliris.stacked_borrows.type.Mutable] Mutability.mutable
attribute [rocq_alias simuliris.stacked_borrows.type.Immutable] Mutability.immutable

@[rocq_alias simuliris.stacked_borrows.type.ref_kind]
inductive RefKind where
  | uniqueRef (twoPhase : Bool)
  | sharedRef
  | rawRef (mutable : Bool)

attribute [rocq_alias simuliris.stacked_borrows.type.UniqueRef] RefKind.uniqueRef
attribute [rocq_alias simuliris.stacked_borrows.type.SharedRef] RefKind.sharedRef
attribute [rocq_alias simuliris.stacked_borrows.type.RawRef] RefKind.rawRef

@[rocq_alias simuliris.stacked_borrows.type.pointer_kind]
inductive PointerKind where
  | refPtr (mutability : Mutability)
  | rawPtr (mutability : Mutability)
  | boxPtr

attribute [rocq_alias simuliris.stacked_borrows.type.RefPtr] PointerKind.refPtr
attribute [rocq_alias simuliris.stacked_borrows.type.RawPtr] PointerKind.rawPtr
attribute [rocq_alias simuliris.stacked_borrows.type.BoxPtr] PointerKind.boxPtr

@[rocq_alias simuliris.stacked_borrows.type.type]
inductive Ty where
  | fixedSize (sz : Nat)
  | reference (kind : PointerKind) (t : Ty)
  | unsafeCell (t : Ty)
  | union (ts : List Ty)
  | product (ts : List Ty)
  | sum (ts : List Ty)

attribute [rocq_alias simuliris.stacked_borrows.type.FixedSize] Ty.fixedSize
attribute [rocq_alias simuliris.stacked_borrows.type.Reference] Ty.reference
attribute [rocq_alias simuliris.stacked_borrows.type.Unsafe] Ty.unsafeCell
attribute [rocq_alias simuliris.stacked_borrows.type.Union] Ty.union
attribute [rocq_alias simuliris.stacked_borrows.type.Product] Ty.product
attribute [rocq_alias simuliris.stacked_borrows.type.Sum] Ty.sum

open Ty

@[rocq_alias simuliris.stacked_borrows.type.is_freeze]
def isFreeze : Ty → Bool
  | .fixedSize _ | .reference .. => true
  | .unsafeCell _ => false
  | .union ts | .product ts | .sum ts => ts.all isFreeze

@[rocq_alias simuliris.stacked_borrows.type.is_freeze_cons_product_inv]
theorem is_freeze_cons_product_inv (t : Ty) (ts : List Ty) (h : isFreeze (product (t :: ts))) :
    isFreeze t ∧ isFreeze (product ts) := by
  simpa only [isFreeze, List.all_cons, Bool.and_eq_true] using h

@[rocq_alias simuliris.stacked_borrows.type.is_freeze_cons_sum_inv]
theorem is_freeze_cons_sum_inv (t : Ty) (ts : List Ty) (h : isFreeze (sum (t :: ts))) :
    isFreeze t ∧ isFreeze (sum ts) := by
  simpa only [isFreeze, List.all_cons, Bool.and_eq_true] using h

@[rocq_alias simuliris.stacked_borrows.type.list_nat_max]
def listNatMax : List Nat → Nat → Nat
  | [], d => d
  | n :: ns, d => max n (listNatMax ns d)

@[rocq_alias simuliris.stacked_borrows.type.list_nat_max_spec]
theorem list_nat_max_spec (ns : List Nat) :
    ns = [] ∧ listNatMax ns 0 = 0 ∨
      listNatMax ns 0 ∈ ns ∧ ∀ i ∈ ns, i ≤ listNatMax ns 0 := by
  induction ns with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons i ns ih =>
    right
    rcases ih with ⟨rfl, _⟩ | ⟨hin, hmax⟩
    · simp [listNatMax]
    rw [listNatMax]
    constructor
    · rcases Nat.le_total i (listNatMax ns 0) with h | h
      · rw [Nat.max_eq_right h]
        exact List.mem_cons_of_mem _ hin
      · rw [Nat.max_eq_left h]
        exact List.mem_cons_self
    · intro j h
      rcases List.mem_cons.mp h with rfl | hj
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (hmax _ hj) (Nat.le_max_right ..)

@[rocq_alias simuliris.stacked_borrows.type.tsize]
def tsize : Ty → Nat
  | .fixedSize sz => sz
  | .reference .. => 1
  | .unsafeCell t => tsize t
  | .union ts => listNatMax (ts.map tsize) 0
  | .product ts => ts.foldl (fun sz t => sz + tsize t) 0
  | .sum ts => 1 + listNatMax (ts.map tsize) 0

@[rocq_alias simuliris.stacked_borrows.type.tsize_product_cons]
theorem tsize_product_cons (t : Ty) (ts : List Ty) :
    tsize (product (t :: ts)) = tsize t + tsize (product ts) := by
  simp only [tsize, List.foldl_cons]
  suffices ∀ n, ts.foldl (fun sz t => sz + tsize t) (tsize t + n) =
      tsize t + ts.foldl (fun sz t => sz + tsize t) n by
    simpa only [Nat.zero_add, Nat.add_zero] using this 0
  induction ts with
  | nil => exact fun _ => rfl
  | cons c ts ih =>
    intro n
    rw [List.foldl_cons, List.foldl_cons, Nat.add_assoc, ih]

@[rocq_alias simuliris.stacked_borrows.type.tsize_subtype_of_product]
theorem tsize_subtype_of_product (t : Ty) (ts : List Ty) (h : t ∈ ts) :
    tsize t ≤ tsize (product ts) := by
  induction ts with
  | nil => contradiction
  | cons c ts ih =>
    rw [tsize_product_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · exact Nat.le_trans (ih hm) (Nat.le_add_left ..)

@[rocq_alias simuliris.stacked_borrows.type.tsize_subtype_of_sum]
theorem tsize_subtype_of_sum (t : Ty) (ts : List Ty) (h : t ∈ ts) :
    (tsize t).succ ≤ tsize (sum ts) := by
  induction ts with
  | nil => contradiction
  | cons c ts ih =>
    simp only [tsize, List.map_cons, listNatMax] at ih ⊢
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

@[rocq_alias simuliris.stacked_borrows.type.tsize_sum_cons_le]
theorem tsize_sum_cons_le (t : Ty) (ts : List Ty) :
    tsize (sum ts) ≤ tsize (sum (t :: ts)) := by
  simp only [tsize, List.map_cons, listNatMax]
  omega

@[rocq_alias simuliris.stacked_borrows.type.tnode_size]
def tnodeSize : Ty → Nat
  | .fixedSize _ => 1
  | .reference _ t | .unsafeCell t => 1 + tnodeSize t
  | .union ts | .product ts | .sum ts =>
    1 + ts.foldl (fun sz t => sz + 1 + tnodeSize t) 0

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_init_le]
theorem foldl_inner_init_le {A : Type _} (fL : Nat → Nat) (fR : A → Nat) (la : List A)
    (le : ∀ n, n ≤ fL n) (n : Nat) :
    n ≤ la.foldl (fun sz a => fL sz + fR a) n := by
  induction la generalizing n with
  | nil => exact Nat.le_refl n
  | cons a la ih => exact Nat.le_trans (Nat.le_trans (le n) (Nat.le_add_right ..)) (ih _)

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_elem_of]
theorem tnode_size_elem_of (t : Ty) (ts : List Ty) (h : t ∈ ts) (n : Nat) :
    tnodeSize t < 1 + ts.foldl (fun sz t => sz + 1 + tnodeSize t) n := by
  induction ts generalizing n with
  | nil => contradiction
  | cons c ts ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · have := foldl_inner_init_le (· + 1) tnodeSize ts Nat.le_succ (n + 1 + tnodeSize t)
      omega
    · exact ih hm _

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_elem_of_union]
theorem tnode_size_elem_of_union (t : Ty) (ts : List Ty) (h : t ∈ ts) :
    tnodeSize t < tnodeSize (union ts) := by
  rw [tnodeSize]
  exact tnode_size_elem_of t ts h 0

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_elem_of_product]
theorem tnode_size_elem_of_product (t : Ty) (ts : List Ty) (h : t ∈ ts) :
    tnodeSize t < tnodeSize (product ts) := by
  rw [tnodeSize]
  exact tnode_size_elem_of t ts h 0

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_elem_of_sum]
theorem tnode_size_elem_of_sum (t : Ty) (ts : List Ty) (h : t ∈ ts) :
    tnodeSize t < tnodeSize (sum ts) := by
  rw [tnodeSize]
  exact tnode_size_elem_of t ts h 0

@[rocq_alias simuliris.stacked_borrows.type.type_elim]
theorem type_elim (P : Ty → Prop)
    (F₁ : ∀ sz, P (fixedSize sz))
    (F₂ : ∀ k t, P t → P (reference k t))
    (F₃ : ∀ t, P t → P (unsafeCell t))
    (F₄ : ∀ ts, (∀ t ∈ ts, P t) → P (union ts))
    (F₅ : ∀ ts, (∀ t ∈ ts, P t) → P (product ts))
    (F₆ : ∀ ts, (∀ t ∈ ts, P t) → P (sum ts)) (t : Ty) : P t :=
  match t with
  | .fixedSize sz => F₁ sz
  | .reference k t => F₂ k t (type_elim P F₁ F₂ F₃ F₄ F₅ F₆ t)
  | .unsafeCell t => F₃ t (type_elim P F₁ F₂ F₃ F₄ F₅ F₆ t)
  | .union ts => F₄ ts (fun t _ => type_elim P F₁ F₂ F₃ F₄ F₅ F₆ t)
  | .product ts => F₅ ts (fun t _ => type_elim P F₁ F₂ F₃ F₄ F₅ F₆ t)
  | .sum ts => F₆ ts (fun t _ => type_elim P F₁ F₂ F₃ F₄ F₅ F₆ t)
termination_by tnodeSize t
decreasing_by
  · rw [tnodeSize]; omega
  · rw [tnodeSize]; omega
  · exact tnode_size_elem_of_union _ _ ‹_›
  · exact tnode_size_elem_of_product _ _ ‹_›
  · exact tnode_size_elem_of_sum _ _ ‹_›

@[rocq_alias simuliris.stacked_borrows.type.type_inhabited]
instance type_inhabited : Inhabited Ty := ⟨fixedSize 0⟩

deriving instance DecidableEq for Mutability
attribute [rocq_alias simuliris.stacked_borrows.type.mutability_eq_dec] instDecidableEqMutability

@[instance, rocq_alias simuliris.stacked_borrows.type.mutability_countable]
opaque mutability_countable : Pos.Countable Mutability :=
  .ofLeftInverse (B := Nat) (fun | .mutable => 0 | .immutable => 1)
    (fun | 0 => .mutable | _ => .immutable) (fun m => by cases m <;> rfl)

deriving instance DecidableEq for PointerKind
attribute [rocq_alias simuliris.stacked_borrows.type.pointer_kind_eq_dec] instDecidableEqPointerKind

@[instance, rocq_alias simuliris.stacked_borrows.type.pointer_kind_countable]
opaque pointer_kind_countable : Pos.Countable PointerKind :=
  .ofPartialInverse (B := (Mutability ⊕ Mutability) ⊕ Unit)
    (fun
      | .refPtr m => .inl (.inl m)
      | .rawPtr m => .inl (.inr m)
      | .boxPtr => .inr ())
    (fun
      | .inl (.inl m) => some (.refPtr m)
      | .inl (.inr m) => some (.rawPtr m)
      | .inr _ => some .boxPtr)
    (fun k => by cases k <;> rfl)

mutual

@[rocq_alias simuliris.stacked_borrows.type.type_beq]
def typeBEq : Ty → Ty → Bool
  | .fixedSize n, .fixedSize m => decide (n = m)
  | .reference k t, .reference k' t' => decide (k = k') && typeBEq t t'
  | .unsafeCell t, .unsafeCell t' => typeBEq t t'
  | .union ts, .union ts' | .product ts, .product ts' | .sum ts, .sum ts' =>
    typeListBEq ts ts'
  | _, _ => false

def typeListBEq : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => typeBEq t u && typeListBEq ts us
  | _, _ => false

end

mutual

@[rocq_alias simuliris.stacked_borrows.type.type_beq_correct]
theorem type_beq_correct (t u : Ty) : typeBEq t u ↔ t = u := by
  cases t <;> cases u <;> simp [typeBEq]
  · intro _; exact type_beq_correct _ _
  · exact type_beq_correct _ _
  · exact typeListBEq_correct _ _
  · exact typeListBEq_correct _ _
  · exact typeListBEq_correct _ _

theorem typeListBEq_correct (ts us : List Ty) : typeListBEq ts us ↔ ts = us := by
  cases ts <;> cases us <;> simp [typeListBEq]
  rw [type_beq_correct, typeListBEq_correct]

end

@[rocq_alias simuliris.stacked_borrows.type.type_eq_dec]
instance type_eq_dec : DecidableEq Ty :=
  fun t u => decidable_of_iff (typeBEq t u = true) (type_beq_correct t u)

def typeToTree : Ty → GenTree (Nat ⊕ PointerKind)
  | .fixedSize sz => .node 0 [.leaf (.inl sz)]
  | .reference k t => .node 1 [.leaf (.inr k), typeToTree t]
  | .unsafeCell t => .node 2 [typeToTree t]
  | .union ts => .node 3 (ts.map typeToTree)
  | .product ts => .node 4 (ts.map typeToTree)
  | .sum ts => .node 5 (ts.map typeToTree)

def typeOfTree : GenTree (Nat ⊕ PointerKind) → Ty
  | .node 0 [.leaf (.inl sz)] => .fixedSize sz
  | .node 1 [.leaf (.inr k), t] => .reference k (typeOfTree t)
  | .node 2 [t] => .unsafeCell (typeOfTree t)
  | .node 3 ts => .union (ts.map typeOfTree)
  | .node 4 ts => .product (ts.map typeOfTree)
  | .node 5 ts => .sum (ts.map typeOfTree)
  | _ => .fixedSize 0

mutual

theorem typeOfTree_toTree (t : Ty) : typeOfTree (typeToTree t) = t := by
  cases t <;> rw [typeToTree, typeOfTree]
  · rw [typeOfTree_toTree]
  · rw [typeOfTree_toTree]
  all_goals rw [typeListOfTree_toTree]

theorem typeListOfTree_toTree (ts : List Ty) :
    (ts.map typeToTree).map typeOfTree = ts := by
  cases ts with
  | nil => rfl
  | cons c ts => rw [List.map_cons, List.map_cons, typeOfTree_toTree, typeListOfTree_toTree]

end

@[instance, rocq_alias simuliris.stacked_borrows.type.type_countable]
opaque type_countable : Pos.Countable Ty :=
  .ofLeftInverse typeToTree typeOfTree typeOfTree_toTree

def subSumTypes' (t : Ty) (cur : Nat) : List (Nat × Ty) :=
  match t with
  | .unsafeCell t => subSumTypes' t cur
  | .union ts => ts.foldl (fun ns t => ns ++ subSumTypes' t cur) []
  | .sum ts => (cur, .sum ts) ::
    ts.foldl (fun ns t => ns ++ subSumTypes' t (cur + 1)) []
  | .product ts =>
    (ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subSumTypes' t sns.1)) (cur, [])).2
  | .fixedSize _ | .reference .. => []

attribute [rocq_alias simuliris.stacked_borrows.type.sub_sum_types'] subSumTypes'

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types]
def subSumTypes (t : Ty) := subSumTypes' t 0

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_O_elem_of]
theorem sub_sum_types_zero_elem_of (ts : List Ty) :
    (0, sum ts) ∈ subSumTypes (sum ts) := by
  rw [subSumTypes, subSumTypes']
  exact List.mem_cons_self

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_fmap]
theorem foldl_inner_app_fmap {A B : Type _} (f : B → List A) (g : A → A)
    (la₀ : List A) (lb : List B) :
    (lb.foldl (fun la b => la ++ f b) la₀).map g =
      lb.foldl (fun la b => la ++ (f b).map g) (la₀.map g) := by
  induction lb generalizing la₀ with
  | nil => rfl
  | cons b lb ih => rw [List.foldl_cons, List.foldl_cons, ih, List.map_append]

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_type'_shift]
theorem sub_sum_type'_shift (t : Ty) (n m : Nat) :
    subSumTypes' t (n + m) = (subSumTypes' t n).map (fun nt => (nt.1 + m, nt.2)) := by
  induction t using type_elim generalizing n with
  | F₁ sz => rw [subSumTypes', subSumTypes']; rfl
  | F₂ k t _ => rw [subSumTypes', subSumTypes']; rfl
  | F₃ t ih => rw [subSumTypes', subSumTypes', ih]
  | F₄ ts ih =>
    rw [subSumTypes', subSumTypes', foldl_inner_app_fmap]
    apply foldl_fun_ext
    intro ns c hc
    rw [ih c hc]
  | F₅ ts ih =>
    rw [subSumTypes', subSumTypes']
    let g : Nat × List (Nat × Ty) → Nat × List (Nat × Ty) :=
      fun sns => (sns.1 + m, sns.2.map (fun nt => (nt.1 + m, nt.2)))
    have eq := foldl_fmap_shift_init
      (fun sns t => (sns.1 + tsize t, sns.2 ++ subSumTypes' t sns.1)) g (n, []) ts
    apply congrArg Prod.snd (eq ?_).symm
    intro sns c hc
    simp only [g, List.map_append, ih c hc, Nat.add_right_comm sns.1 m]
  | F₆ ts ih =>
    rw [subSumTypes', subSumTypes', List.map_cons, foldl_inner_app_fmap]
    congr 1
    apply foldl_fun_ext
    intro ns c hc
    rw [Nat.add_right_comm n m 1, ih c hc]

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_elem_of]
theorem foldl_inner_app_elem_of {A B : Type _} (f : B → List A) (la₀ : List A) (lb : List B)
    (a : A) (h : a ∈ lb.foldl (fun la b => la ++ f b) la₀) :
    a ∈ la₀ ∨ ∃ b ∈ lb, a ∈ f b := by
  induction lb generalizing la₀ with
  | nil => exact .inl h
  | cons b lb ih =>
    rcases ih _ h with hin | ⟨b', hb, ha⟩
    · rcases List.mem_append.mp hin with ha | ha
      · exact .inl ha
      · exact .inr ⟨b, List.mem_cons_self, ha⟩
    · exact .inr ⟨b', List.mem_cons_of_mem _ hb, ha⟩

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_not_nil]
theorem foldl_inner_app_not_nil {A B : Type _} (f : B → List A) (lb : List B)
    (h : lb.foldl (fun la b => la ++ f b) [] ≠ []) : ∃ b ∈ lb, f b ≠ [] := by
  cases he : lb.foldl (fun la b => la ++ f b) [] with
  | nil => exact (h he).elim
  | cons a la =>
    rcases foldl_inner_app_elem_of f [] lb a (by rw [he]; exact List.mem_cons_self)
      with hin | ⟨b, hb, ha⟩
    · contradiction
    · exact ⟨b, hb, List.ne_nil_of_mem ha⟩

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_elem_of_2]
theorem foldl_inner_app_elem_of_2 {A B C : Type _} (fL : C → B → C) (fR : B → C → List A)
    (c₀ : C) (la₀ : List A) (lb : List B) (a : A)
    (h : a ∈ (lb.foldl (fun cla b => (fL cla.1 b, cla.2 ++ fR b cla.1)) (c₀, la₀)).2) :
    a ∈ la₀ ∨ ∃ b c, b ∈ lb ∧ a ∈ fR b c := by
  induction lb generalizing c₀ la₀ with
  | nil => exact .inl h
  | cons b lb ih =>
    rcases ih (fL c₀ b) (la₀ ++ fR b c₀) h with hin | ⟨b', c, hb, ha⟩
    · rcases List.mem_append.mp hin with ha | ha
      · exact .inl ha
      · exact .inr ⟨b, c₀, List.mem_cons_self, ha⟩
    · exact .inr ⟨b', c, List.mem_cons_of_mem _ hb, ha⟩

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_not_nil_2]
theorem foldl_inner_app_not_nil_2 {A B C : Type _} (fL : C → B → C) (fR : B → C → List A)
    (c : C) (lb : List B)
    (h : (lb.foldl (fun cla b => (fL cla.1 b, cla.2 ++ fR b cla.1)) (c, [])).2 ≠ []) :
    ∃ b c, b ∈ lb ∧ fR b c ≠ [] := by
  cases he : (lb.foldl (fun cla b => (fL cla.1 b, cla.2 ++ fR b cla.1)) (c, [])).2 with
  | nil => exact (h he).elim
  | cons a la =>
    rcases foldl_inner_app_elem_of_2 fL fR c [] lb a (by rw [he]; exact List.mem_cons_self)
      with hin | ⟨b, c', hb, ha⟩
    · contradiction
    · exact ⟨b, c', hb, List.ne_nil_of_mem ha⟩

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_ne]
theorem sub_sum_types_ne (t : Ty) : subSumTypes t ≠ [] →
    match t with
    | .unsafeCell t => subSumTypes t ≠ []
    | .union ts | .product ts => ∃ c ∈ ts, subSumTypes c ≠ []
    | .sum _ => True
    | _ => False := by
  intro h
  cases t <;> rw [subSumTypes, subSumTypes'] at h
  case fixedSize | reference => exact h rfl
  case unsafeCell => exact h
  case union ts => exact foldl_inner_app_not_nil (fun c => subSumTypes' c 0) ts h
  case product ts =>
    obtain ⟨t, c, ht, hn⟩ :=
      foldl_inner_app_not_nil_2 (fun n t => n + tsize t) subSumTypes' 0 ts h
    rw [← Nat.zero_add c, sub_sum_type'_shift] at hn
    refine ⟨t, ht, fun he => hn ?_⟩
    unfold subSumTypes at he
    rw [he, List.map_nil]
  case sum => trivial

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_elem_of_init_2]
theorem foldl_inner_app_elem_of_init_2 {A B C : Type _} (fL : C → B → C) (fR : B → C → List A)
    (c₀ : C) (la₀ : List A) (lb : List B) (a : A) (h : a ∈ la₀) :
    a ∈ (lb.foldl (fun cla b => (fL cla.1 b, cla.2 ++ fR b cla.1)) (c₀, la₀)).2 := by
  induction lb generalizing c₀ la₀ with
  | nil => exact h
  | cons b lb ih => exact ih (fL c₀ b) _ (List.mem_append.mpr (.inl h))

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_product_first]
theorem sub_sum_types_product_first (t c : Ty) (ts : List Ty) (n : Nat)
    (h : (n, t) ∈ subSumTypes c) :
    (n, t) ∈ subSumTypes (product (c :: ts)) := by
  rw [subSumTypes, subSumTypes', List.foldl_cons]
  exact foldl_inner_app_elem_of_init_2 (fun n t => n + tsize t) subSumTypes' _
    ([] ++ subSumTypes' c 0) ts _ h

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_foldl]
theorem sub_sum_types_foldl (n m : Nat) (la lb : List (Nat × Ty)) (ts : List Ty) :
    let lR := ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subSumTypes' t sns.1)) (n, lb)
    ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subSumTypes' t sns.1))
        (n + m, la ++ lb.map (fun nt => (nt.1 + m, nt.2))) =
      (lR.1 + m, la ++ lR.2.map (fun nt => (nt.1 + m, nt.2))) := by
  induction ts generalizing n lb with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [sub_sum_type'_shift, List.append_assoc, ← List.map_append,
      Nat.add_right_comm n m (tsize t), ih]

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_product_further]
theorem sub_sum_types_product_further (t c : Ty) (ts : List Ty) (n : Nat)
    (h : (n, t) ∈ subSumTypes (product ts)) :
    (tsize c + n, t) ∈ subSumTypes (product (c :: ts)) := by
  rw [subSumTypes, subSumTypes'] at h
  rw [subSumTypes, subSumTypes', List.foldl_cons]
  have he := sub_sum_types_foldl 0 (tsize c) (subSumTypes' c 0) [] ts
  simp only [List.map_nil, List.append_nil] at he
  simp only [List.nil_append, he, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨(n, t), h, Prod.ext (Nat.add_comm ..) rfl⟩)

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_elem_of_init]
theorem foldl_inner_app_elem_of_init {A B : Type _} (f : List A → B → List A)
    (la₀ : List A) (lb : List B) (a : A) (h : a ∈ la₀) :
    a ∈ lb.foldl (fun la b => la ++ f la b) la₀ := by
  induction lb generalizing la₀ with
  | nil => exact h
  | cons b lb ih => exact ih _ (List.mem_append.mpr (.inl h))

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_sum_first]
theorem sub_sum_types_sum_first (t c : Ty) (ts : List Ty) (n : Nat)
    (h : (n, t) ∈ subSumTypes c) : (n.succ, t) ∈ subSumTypes (sum (c :: ts)) := by
  rw [subSumTypes, subSumTypes', List.foldl_cons]
  apply List.mem_cons_of_mem
  apply foldl_inner_app_elem_of_init (fun _ u => subSumTypes' u (0+1))
  rw [List.nil_append, sub_sum_type'_shift]
  exact List.mem_map.mpr ⟨(n, t), h, rfl⟩

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_init_lt]
theorem foldl_inner_init_lt {A : Type _} (fL : Nat → Nat) (fR : A → Nat) (la : List A)
    (mono : ∀ n m, n < m → fL n < fL m) (n m : Nat) (lt : n < m) :
    la.foldl (fun sz a => fL sz + fR a) n < la.foldl (fun sz a => fL sz + fR a) m := by
  induction la generalizing n m with
  | nil => exact lt
  | cons a la ih => exact ih _ _ (Nat.add_lt_add_right (mono n m lt) (fR a))

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_product_cons_lt]
theorem tnode_size_product_cons_lt (c : Ty) (ts : List Ty) :
    tnodeSize (product ts) < tnodeSize (product (c :: ts)) := by
  rw [tnodeSize, tnodeSize, List.foldl_cons]
  exact Nat.add_lt_add_left (foldl_inner_init_lt (· + 1) tnodeSize ts
    (fun _ _ h => Nat.succ_lt_succ h) 0 (0 + 1 + tnodeSize c) (by omega)) 1

@[rocq_alias simuliris.stacked_borrows.type.tnode_size_sum_cons_lt]
theorem tnode_size_sum_cons_lt (c : Ty) (ts : List Ty) :
    tnodeSize (sum ts) < tnodeSize (sum (c :: ts)) := by
  rw [tnodeSize, tnodeSize, List.foldl_cons]
  exact Nat.add_lt_add_left (foldl_inner_init_lt (· + 1) tnodeSize ts
    (fun _ _ h => Nat.succ_lt_succ h) 0 (0 + 1 + tnodeSize c) (by omega)) 1

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types'_le]
theorem sub_sum_types'_le (n m : Nat) (c t : Ty) (h : (n, c) ∈ subSumTypes' t m) :
    m ≤ n := by
  rw [← Nat.zero_add m, sub_sum_type'_shift] at h
  obtain ⟨⟨i, u⟩, _, he⟩ := List.mem_map.mp h
  cases he
  exact Nat.le_add_left ..

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_sum_eq]
theorem sub_sum_types_sum_eq (ts₁ ts₂ : List Ty)
    (h : (0, sum ts₁) ∈ subSumTypes (sum ts₂)) : ts₁ = ts₂ := by
  rw [subSumTypes, subSumTypes'] at h
  rcases List.mem_cons.mp h with he | hin
  · cases he; rfl
  rcases foldl_inner_app_elem_of (fun c => subSumTypes' c (0+1)) [] ts₂ _ hin with hnil |
    ⟨c, _, hc⟩
  · contradiction
  · have := sub_sum_types'_le _ _ _ _ hc
    omega

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_elem_of]
theorem sub_sum_types_elem_of (n : Nat) (t : Ty) (ts : List Ty)
    (h : (n, t) ∈ subSumTypes (sum ts)) :
    (n = 0 ∧ t = sum ts) ∨ (0 < n ∧ ∃ c ∈ ts, (n - 1, t) ∈ subSumTypes c) := by
  rw [subSumTypes, subSumTypes'] at h
  rcases List.mem_cons.mp h with he | hin
  · cases he; exact .inl ⟨rfl, rfl⟩
  rcases foldl_inner_app_elem_of (fun c => subSumTypes' c (0+1)) [] ts _ hin with hnil |
    ⟨c, hc, h'⟩
  · contradiction
  · rw [sub_sum_type'_shift] at h'
    obtain ⟨⟨i, u⟩, hi, he⟩ := List.mem_map.mp h'
    cases he
    exact .inr ⟨Nat.zero_lt_succ i, c, hc, hi⟩

@[rocq_alias simuliris.stacked_borrows.type.foldl_inner_app_elem_of_inv]
theorem foldl_inner_app_elem_of_inv {A B : Type _} (f : B → List A) (la₀ : List A)
    (lb : List B) (a : A) : a ∈ lb.foldl (fun la b => la ++ f b) la₀ ↔
    a ∈ la₀ ∨ ∃ b ∈ lb, a ∈ f b := by
  induction lb generalizing la₀ with
  | nil => simp
  | cons b lb ih =>
    rw [List.foldl_cons, ih, List.mem_append]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_elem_of_2]
theorem sub_sum_types_elem_of_2 (n : Nat) (t : Ty) (ts : List Ty) :
    (n, t) ∈ subSumTypes (sum ts) ↔
    (n = 0 ∧ t = sum ts) ∨ (0 < n ∧ ∃ c ∈ ts, (n - 1, t) ∈ subSumTypes c) := by
  refine ⟨sub_sum_types_elem_of n t ts, ?_⟩
  rw [subSumTypes, subSumTypes']
  rintro (⟨rfl, rfl⟩ | ⟨hn, c, hc, h⟩)
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [foldl_inner_app_elem_of_inv]
    refine .inr ⟨c, hc, ?_⟩
    rw [sub_sum_type'_shift]
    exact List.mem_map.mpr ⟨(n - 1, t), h, Prod.ext (Nat.sub_add_cancel hn) rfl⟩

@[rocq_alias simuliris.stacked_borrows.type.sub_sum_types_sum_further]
theorem sub_sum_types_sum_further (tn : List Ty) (c : Ty) (ts : List Ty) (n : Nat)
    (hn : 0 < n) (h : (n, sum tn) ∈ subSumTypes (sum ts)) :
    (n, sum tn) ∈ subSumTypes (sum (c :: ts)) := by
  rw [sub_sum_types_elem_of_2] at h ⊢
  rcases h with ⟨rfl, _⟩ | ⟨_, u, hu, h'⟩
  · omega
  · exact .inr ⟨hn, u, List.mem_cons_of_mem _ hu, h'⟩

def subRefTypes' (t : Ty) (cur : Nat) : List (Nat × Ty) :=
  match t with
  | .reference pk t => [(cur, .reference pk t)]
  | .unsafeCell t => subRefTypes' t cur
  | .union ts => ts.foldl (fun ns t => ns ++ subRefTypes' t cur) []
  | .sum ts =>
    ts.foldl (fun ns t => ns ++ subRefTypes' t (cur + 1)) []
  | .product ts =>
    (ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subRefTypes' t sns.1)) (cur, [])).2
  | .fixedSize _ => []

attribute [rocq_alias simuliris.stacked_borrows.type.sub_ref_types'] subRefTypes'

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types]
def subRefTypes (t : Ty) := subRefTypes' t 0

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_O_elem_of]
theorem sub_ref_types_zero_elem_of (pk : PointerKind) (t : Ty) :
    (0, reference pk t) ∈ subRefTypes (reference pk t) := by
  rw [subRefTypes, subRefTypes']
  exact List.mem_cons_self

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_type'_shift]
theorem sub_ref_type'_shift (t : Ty) (n m : Nat) :
    subRefTypes' t (n + m) = (subRefTypes' t n).map (fun nt => (nt.1 + m, nt.2)) := by
  induction t using type_elim generalizing n with
  | F₁ sz => rw [subRefTypes', subRefTypes']; rfl
  | F₂ k t _ => rw [subRefTypes', subRefTypes']; rfl
  | F₃ t ih => rw [subRefTypes', subRefTypes', ih]
  | F₄ ts ih =>
    rw [subRefTypes', subRefTypes', foldl_inner_app_fmap]
    apply foldl_fun_ext
    intro ns c hc
    rw [ih c hc]
  | F₅ ts ih =>
    rw [subRefTypes', subRefTypes']
    let g : Nat × List (Nat × Ty) → Nat × List (Nat × Ty) :=
      fun sns => (sns.1 + m, sns.2.map (fun nt => (nt.1 + m, nt.2)))
    have eq := foldl_fmap_shift_init
      (fun sns t => (sns.1 + tsize t, sns.2 ++ subRefTypes' t sns.1)) g (n, []) ts
    apply congrArg Prod.snd (eq ?_).symm
    intro sns c hc
    simp only [g, List.map_append, ih c hc, Nat.add_right_comm sns.1 m]
  | F₆ ts ih =>
    rw [subRefTypes', subRefTypes', foldl_inner_app_fmap]
    apply foldl_fun_ext
    intro ns c hc
    rw [Nat.add_right_comm n m 1, ih c hc]

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_product_first]
theorem sub_ref_types_product_first (t : Ty) (ts : List Ty) (n : Nat × Ty)
    (h : n ∈ subRefTypes t) :
    n ∈ subRefTypes (product (t :: ts)) := by
  rw [subRefTypes, subRefTypes', List.foldl_cons]
  exact foldl_inner_app_elem_of_init_2 (fun n t => n + tsize t) subRefTypes' _
    ([] ++ subRefTypes' t 0) ts _ h

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_foldl]
theorem sub_ref_types_foldl (n m : Nat) (la lb : List (Nat × Ty)) (ts : List Ty) :
    let lR := ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subRefTypes' t sns.1)) (n, lb)
    ts.foldl (fun sns t => (sns.1 + tsize t, sns.2 ++ subRefTypes' t sns.1))
        (n + m, la ++ lb.map (fun nt => (nt.1 + m, nt.2))) =
      (lR.1 + m, la ++ lR.2.map (fun nt => (nt.1 + m, nt.2))) := by
  induction ts generalizing n lb with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [sub_ref_type'_shift, List.append_assoc, ← List.map_append,
      Nat.add_right_comm n m (tsize t), ih]

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_product_further]
theorem sub_ref_types_product_further (c : Ty) (ts : List Ty) (tr : Ty) (pk : PointerKind) (n : Nat)
    (h : (n, reference pk tr) ∈ subRefTypes (product ts)) :
    (tsize c + n, reference pk tr) ∈ subRefTypes (product (c :: ts)) := by
  rw [subRefTypes, subRefTypes'] at h
  rw [subRefTypes, subRefTypes', List.foldl_cons]
  have he := sub_ref_types_foldl 0 (tsize c) (subRefTypes' c 0) [] ts
  simp only [List.map_nil, List.append_nil] at he
  simp only [List.nil_append, he, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨(n, reference pk tr), h, Prod.ext (Nat.add_comm ..) rfl⟩)

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_sum_first]
theorem sub_ref_types_sum_first (t c : Ty) (ts : List Ty) (n : Nat)
    (h : (n, t) ∈ subRefTypes c) : (n.succ, t) ∈ subRefTypes (sum (c :: ts)) := by
  rw [subRefTypes, subRefTypes', List.foldl_cons]
  apply foldl_inner_app_elem_of_init (fun _ u => subRefTypes' u (0+1))
  rw [List.nil_append, sub_ref_type'_shift]
  exact List.mem_map.mpr ⟨(n, t), h, rfl⟩

@[rocq_alias simuliris.stacked_borrows.type.sub_ref_types_sum_further]
theorem sub_ref_types_sum_further (t c : Ty) (ts : List Ty) (n : Nat)
    (h : (n, t) ∈ subRefTypes (sum ts)) : (n, t) ∈ subRefTypes (sum (c :: ts)) := by
  rw [subRefTypes, subRefTypes', foldl_inner_app_elem_of_inv] at h ⊢
  rcases h with hnil | ⟨u, hu, h'⟩
  · contradiction
  · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h'⟩

end Simuliris.StackedBorrows
