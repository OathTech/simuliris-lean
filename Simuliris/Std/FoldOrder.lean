/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.Std.Countable

/-! The concrete order of stdpp `gmap_fold` and `mapset_elements`.

The Tree Borrows end-of-call semantics sequences partial operations. Recover
the Rocq enumeration even when no commutativity lemma is available. We only
need the codes for keys of these folds. They are independent of the order
used for storage by `Std.ExtTreeMap`. -/

@[expose] public section

namespace Simuliris.Stdpp

class FoldCode (K : Type _) where
  code : K → Pos
  code_inj : Function.Injective code

namespace FoldCode

/-- `gmap.v:261–277` applies the root action, then the left and then the
right subtree. Thus the list for a right fold visits right, left, root.
The least significant bit selects the first subtree. -/
inductive Traversal : List Pos → Prop where
  | empty : Traversal []
  | node {l r} (entry : Option Unit) (left : Traversal l) (right : Traversal r) :
      Traversal (r.map Pos.xI ++ l.map Pos.xO ++ entry.toList.map (fun _ => Pos.xH))

/-- The node equation of `gmap_dep_ne_fold` (stdpp/gmap.v:266–272).
The accumulator sees the root, left and right in that order. At path `i`
a local key `p` has global code `p ++ i.reverse`. At the root this is `p`. -/
theorem fold_node {B : Type _} (f : Pos → B → B) (b : B) (i : Pos)
    (l r : List Pos) (entry : Option Unit) :
    (r.map Pos.xI ++ l.map Pos.xO ++ entry.toList.map (fun _ => Pos.xH)).foldr
        (fun p => f (p ++ i.reverse)) b =
      r.foldr (fun p => f (p ++ i.xI.reverse))
        (l.foldr (fun p => f (p ++ i.xO.reverse))
          (entry.elim b fun _ => f i.reverse b)) := by
  have he : Pos.xH ++ i.reverse = i.reverse := Pos.app_1_left_id _
  cases entry <;>
    simp only [List.foldr_append, List.foldr_map, Option.toList, List.foldr_cons,
      List.foldr_nil, Option.elim, he, Pos.reverse_x0, Pos.reverse_xI,
      ← Pos.app_assoc.assoc] <;> rfl

def before : Pos → Pos → Bool
  | .xH, .xH => true
  | .xH, _ => false
  | .xI p, .xI q | .xO p, .xO q => before p q
  | .xO _, .xI _ => false
  | _, _ => true

theorem before_total (p q : Pos) : (before p q || before q p) = true := by
  induction p generalizing q <;> cases q <;> first | rfl | apply_assumption

theorem before_trans (p q r : Pos) : before p q → before q r → before p r := by
  induction p generalizing q r <;> cases q <;> cases r <;>
    first | exact fun _ _ => rfl | (intros; contradiction) | apply_assumption

theorem Traversal.ordered {ps} (h : Traversal ps) :
    ps.Pairwise (fun a b => before a b = true ∧ before b a = false) := by
  induction h with
  | empty => exact .nil
  | node e _ _ il ir =>
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨⟨ir, il, ?_⟩, ?_, ?_⟩
    · rintro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl, rfl⟩
    · cases e <;> simp
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with h | h <;>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> exact ⟨rfl, rfl⟩

def enumerate {A : Type _} (key : A → Pos) (xs : List A) : List A :=
  xs.mergeSort (fun a b => before (key a) (key b))

theorem perm {A : Type _} (key : A → Pos) (xs : List A) : (enumerate key xs).Perm xs :=
  List.mergeSort_perm _ _

/-- Sorting any enumeration of the same entries reproduces the trie fold
exactly, including for noncommuting functions and partial accumulators. -/
theorem enumerate_eq_of_traversal {A : Type _} (key : A → Pos) {xs ys : List A}
    (hp : xs.Perm ys) (ht : Traversal (ys.map key)) : enumerate key xs = ys := by
  have he := (perm key xs).trans hp
  have ho := List.pairwise_map.mp ht.ordered
  have hs : (enumerate key xs).Pairwise (fun a b => before (key a) (key b) = true) :=
    List.pairwise_mergeSort (le := fun a b => before (key a) (key b))
      (fun a b c => before_trans _ _ _) (fun a b => before_total _ _) xs
  refine he.eq_of_pairwise ?_ hs (ho.imp fun h => h.1)
  intro a b ha hb
  let R := fun x y => before (key x) (key y) = true → before (key y) (key x) = true → x = y
  have h₁ : ys.Pairwise R := ho.imp fun h _ he => Bool.noConfusion (h.2.symm.trans he)
  have h₂ : ys.Pairwise (flip R) := ho.imp fun h he _ => Bool.noConfusion (h.2.symm.trans he)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl) h₁ h₂ (he.mem_iff.mp ha) hb

private theorem Traversal.singleton (p : Pos) : Traversal [p] := by
  induction p with
  | xH => exact .node (some ()) .empty .empty
  | xO _ ih => exact .node none ih .empty
  | xI _ ih => exact .node none .empty ih

private theorem Traversal.insert {xs : List Pos} (h : Traversal xs) (p : Pos) (hp : p ∉ xs) :
    ∃ ys, Traversal ys ∧ ys.Perm (p :: xs) := by
  induction h generalizing p with
  | empty => exact ⟨_, .singleton p, .rfl⟩
  | @node l r entry hl hr il ir =>
    cases p with
    | xH =>
      cases entry with
      | some u => simp at hp
      | none =>
        refine ⟨_, .node (some ()) hl hr, ?_⟩
        exact List.perm_middle
    | xO p =>
      obtain ⟨ys, ht, hy⟩ := il p (fun e => hp (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem e))))
      refine ⟨_, .node entry ht hr, ?_⟩
      apply List.Perm.trans ((List.Perm.append_left _ (hy.map Pos.xO)).append_right _)
      exact (List.perm_middle.append_right _)
    | xI p =>
      obtain ⟨ys, ht, hy⟩ := ir p (fun e => hp (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem e))))
      exact ⟨_, .node entry hl ht, ((hy.map Pos.xI).append_right _).append_right _⟩

private theorem exists_traversal {xs : List Pos} (h : xs.Nodup) :
    ∃ ys, Traversal ys ∧ ys.Perm xs := by
  induction xs with
  | nil => exact ⟨_, .empty, .rfl⟩
  | cons p xs ih =>
    obtain ⟨hp, hx⟩ := List.nodup_cons.mp h
    obtain ⟨ys, ht, hy⟩ := ih hx
    obtain ⟨zs, hu, hz⟩ := ht.insert p (mt hy.mem_iff.mp hp)
    exact ⟨zs, hu, hz.trans (hy.cons p)⟩

/-- Every collection of distinct codes, when sorted, is a traversal.
Together with `enumerate_eq_of_traversal` this characterizes the result uniquely. -/
theorem enumerate_traversal {A : Type _} (key : A → Pos) {xs : List A}
    (h : (xs.map key).Nodup) : Traversal ((enumerate key xs).map key) := by
  obtain ⟨ys, ht, hp⟩ := exists_traversal h
  have he := enumerate_eq_of_traversal id hp.symm (by simpa using ht)
  unfold enumerate
  rw [List.map_mergeSort (s := before) (fun _ _ _ _ => rfl)]
  change Traversal (enumerate id (xs.map key))
  rwa [he]

instance : FoldCode Pos := ⟨id, fun {_ _} h => h⟩
instance : FoldCode Nat := ⟨Pos.ofNat, Pos.Pos_ofNat_inj⟩
instance : FoldCode Bool where
  code b := if b then .xH else .xO .xH
  code_inj := by intro a b; cases a <;> cases b <;> simp

instance : FoldCode Int where
  code
    | .ofNat 0 => .xH
    | .ofNat (n + 1) => .xO (Pos.ofNat n)
    | .negSucc n => .xI (Pos.ofNat n)
  code_inj := by
    rintro (⟨_|_⟩ | ⟨_⟩) (⟨_|_⟩ | ⟨_⟩) <;>
      simp [Pos.Pos_ofNat_inj.eq_iff]
    rintro rfl
    rfl

-- stdpp/countable.v:176–199, interleaving the two components' bits.
def prodEncodeFst : Pos → Pos
  | .xH => .xH
  | .xO p => .xO (.xO (prodEncodeFst p))
  | .xI p => .xI (.xO (prodEncodeFst p))

def prodEncodeSnd : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xO (.xO (prodEncodeSnd p))
  | .xI p => .xO (.xI (prodEncodeSnd p))

def prodEncode : Pos → Pos → Pos
  | .xH, .xH => .xI .xH
  | .xO p, .xH => .xO (.xI (prodEncodeFst p))
  | .xI p, .xH => .xI (.xI (prodEncodeFst p))
  | .xH, .xO q => .xI (.xO (prodEncodeSnd q))
  | .xH, .xI q => .xI (.xI (prodEncodeSnd q))
  | .xO p, .xO q => .xO (.xO (prodEncode p q))
  | .xO p, .xI q => .xO (.xI (prodEncode p q))
  | .xI p, .xO q => .xI (.xO (prodEncode p q))
  | .xI p, .xI q => .xI (.xI (prodEncode p q))

-- The two projections in stdpp/countable.v:200–236, evaluated together.
private def prodDecode : Pos → Option Pos × Option Pos
  | .xH => (some .xH, none)
  | .xO .xH => (none, some .xH)
  | .xI .xH => (some .xH, some .xH)
  | .xO (.xO p) => ((prodDecode p).1.map .xO, (prodDecode p).2.map .xO)
  | .xI (.xO p) => (some ((prodDecode p).1.elim .xH .xI), (prodDecode p).2.map .xO)
  | .xO (.xI p) => ((prodDecode p).1.map .xO, some ((prodDecode p).2.elim .xH .xI))
  | .xI (.xI p) => (some ((prodDecode p).1.elim .xH .xI), some ((prodDecode p).2.elim .xH .xI))

private theorem prodDecode_encode (p q : Pos) :
    prodDecode (prodEncode p q) = (some p, some q) := by
  have fst (r : Pos) : prodDecode (prodEncodeFst r) = (some r, none) := by
    induction r <;> simp [prodEncodeFst, prodDecode, *]
  have snd (r : Pos) : prodDecode (prodEncodeSnd r) = (none, some r) := by
    induction r <;> simp [prodEncodeSnd, prodDecode, *]
  induction p generalizing q <;> cases q <;> simp [prodEncode, prodDecode, *]

variable {K V : Type _}

instance [FoldCode K] [FoldCode V] : FoldCode (K × V) where
  code x := prodEncode (code x.1) (code x.2)
  code_inj := by
    intro a b h
    have he := congrArg prodDecode h
    rw [prodDecode_encode, prodDecode_encode] at he
    exact Prod.ext (code_inj (Option.some.inj (Prod.mk.inj he).1))
      (code_inj (Option.some.inj (Prod.mk.inj he).2))

instance [FoldCode K] : FoldCode (List K) where
  code xs := Pos.flatten (xs.map code)
  code_inj := by
    intro a b h
    have he := congrArg Pos.unflatten h
    rw [Pos.unflatten_flatten, Pos.unflatten_flatten] at he
    apply (List.map_inj_right (f := code (K := K)) fun _ _ heq => code_inj heq).mp
    exact Option.some.inj he

instance [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [FoldCode K] [FoldCode V] :
    FoldCode (GMap K V) where
  code m := code (enumerate (code ∘ Prod.fst) m.toList)
  code_inj := by
    intro m n h
    have hp : m.toList.Perm n.toList := by
      refine (perm (code ∘ Prod.fst) m.toList).symm.trans ?_
      rw [code_inj h]
      exact perm _ _
    apply GMap.ext
    intro k
    apply Option.ext
    intro v
    rw [← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      ← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    exact hp.mem_iff

end FoldCode
end Simuliris.Stdpp
