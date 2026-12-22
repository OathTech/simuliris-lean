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

namespace FoldCode

/-- `gmap.v:261–277` applies the root action, then the left and then the
right subtree. Thus the list for a right fold visits right, left, root.
The least significant bit selects the first subtree. -/
inductive Traversal : List Pos → Prop where
  | empty : Traversal []
  | node {l r} (entry : Option Unit) (left : Traversal l) (right : Traversal r) :
      Traversal (r.map Pos.xI ++ l.map Pos.xO ++ entry.toList.map (fun _ => Pos.xH))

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

instance : FoldCode Pos := ⟨id⟩
instance : FoldCode Nat := ⟨Pos.ofNat⟩
instance : FoldCode Bool := ⟨fun b => if b then .xH else .xO .xH⟩

instance : FoldCode Int where
  code
    | .ofNat 0 => .xH
    | .ofNat (n + 1) => .xO (Pos.ofNat n)
    | .negSucc n => .xI (Pos.ofNat n)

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

variable {K V : Type _}

instance [FoldCode K] [FoldCode V] : FoldCode (K × V) :=
  ⟨fun x => prodEncode (code x.1) (code x.2)⟩

instance [FoldCode K] : FoldCode (List K) := ⟨fun xs => Pos.flatten (xs.map code)⟩

instance [Ord K] [Std.TransOrd K] [FoldCode K] [FoldCode V] : FoldCode (GMap K V) :=
  ⟨fun m => code (enumerate (code ∘ Prod.fst) m.toList)⟩

end FoldCode
end Simuliris.Stdpp
