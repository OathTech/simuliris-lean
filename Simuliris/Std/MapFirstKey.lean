/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
-/
module

public import Simuliris.Std.FiniteMapFold

/-! First-key induction for folds, corresponding to stdpp/fin_maps.v. -/

@[expose] public section

namespace Simuliris

open Iris.Std Stdpp Stdpp.FoldCode GMap

variable {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [FoldCode K]

private def firstOrder (a b : K × V) :=
  before (code a.1) (code b.1) = true ∧
    (before (code b.1) (code a.1) = true → compare a.1 b.1 = .lt)

-- Stability preserves key order on ties, even without assuming code injectivity.
omit [Std.LawfulEqOrd K] in
private theorem entries_ordered (m : GMap K V) :
    (enumerate (code ∘ Prod.fst) m.toList).Pairwise firstOrder := by
  let le := fun a b : K × V => before (code a.1) (code b.1)
  have ht : ∀ a b c, le a b → le b c → le a c := fun _ _ _ => before_trans _ _ _
  have ho : ∀ a b, (le a b || le b a) = true := fun _ _ => before_total _ _
  have hc := Std.ExtTreeMap.ordered_keys_toList (t := m)
  change (m.toList.mergeSort le).Pairwise firstOrder
  generalize m.toList = l at *
  induction l with
  | nil => simp
  | cons x l ih =>
    have hs := List.pairwise_mergeSort ht ho (x :: l)
    obtain ⟨l₁, l₂, h, h', hn⟩ := List.mergeSort_cons ht ho x l
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hc
    have hi := ih hl
    rw [h, List.pairwise_append, List.pairwise_cons] at hs ⊢
    rw [h', List.pairwise_append] at hi
    refine ⟨hi.1, ⟨?_, hi.2.1⟩, ?_⟩
    · intro y hy
      refine ⟨hs.2.1.1 y hy, fun _ => hx y ?_⟩
      rw [← List.mem_mergeSort (le := le), h']
      exact List.mem_append_right _ hy
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hs.2.2 a ha _ (by simp), fun he => by
          have hn' := hn a ha
          change le _ _ = true at he
          simp [he] at hn'⟩
      · exact hi.2.2 a ha b hb

def MapFirstKey (k : K) (v : V) (m : GMap K V) : Prop :=
  enumerate (code ∘ Prod.fst) (m.insert k v).toList =
    (k, v) :: enumerate (code ∘ Prod.fst) m.toList

omit [Std.LawfulEqOrd K] in
theorem map_fold_insert_first_key {B : Type _} {m : GMap K V} {k : K} {v : V}
    (f : K → V → B → B) (b : B) (h : MapFirstKey k v m) :
    mapFold f b (m.insert k v) = f k v (mapFold f b m) := by
  unfold mapFold
  rw [h, List.foldr_cons]

theorem map_first_key_ind [DecidableEq K] (P : GMap K V → Prop) (hemp : P ∅)
    (hins : ∀ k v m, m[k]? = none → MapFirstKey k v m → P m → P (m.insert k v))
    (m : GMap K V) : P m := by
  suffices ∀ l : List (K × V), ∀ n : GMap K V, enumerate (code ∘ Prod.fst) n.toList = l → P n from
    this _ m rfl
  intro l
  induction l with
  | nil =>
    intro n hn
    have hd := perm (code ∘ Prod.fst) n.toList
    rw [hn] at hd
    rw [Std.ExtTreeMap.toList_eq_nil_iff.mp hd.symm.eq_nil]
    exact hemp
  | cons kv l ih =>
    intro n hn
    obtain ⟨k, v⟩ := kv
    have hp := perm (code ∘ Prod.fst) n.toList
    have hs := entries_ordered n
    have hd : NoDupKeys (enumerate (code ∘ Prod.fst) n.toList) :=
      (hp.symm.map Prod.fst).nodup (LawfulFiniteMap.toList_noDupKeys (m := n))
    rw [hn] at hp hs hd
    have he : (n.erase k).insert k v = n := by
      apply GMap.ext
      intro j
      by_cases hj : j = k
      · subst j
        rw [Std.ExtTreeMap.getElem?_insert_self]
        exact (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (hp.mem_iff.mp (.head _))).symm
      · rw [lookup_insert_ne hj, lookup_erase_ne hj]
    have hl : enumerate (code ∘ Prod.fst) (n.erase k).toList = l := by
      have hf : (((k, v) :: l).filter fun p => decide (p.1 ≠ k)) = l := by
        rw [List.filter_cons_of_neg (by simp)]
        apply List.filter_eq_self.mpr
        intro p h
        exact decide_eq_true fun heq => (List.nodup_cons.mp hd).1
          (List.mem_map.mpr ⟨p, h, heq⟩)
      have hs' := entries_ordered (n.erase k)
      apply List.Perm.eq_of_pairwise _ hs' (List.pairwise_cons.mp hs).2
      · apply (perm (code ∘ Prod.fst) (n.erase k).toList).trans
        rw [← hf]
        apply List.Perm.trans _ (hp.filter _).symm
        have nodup (t : GMap K V) : t.toList.Nodup :=
          List.nodup_iff_pairwise_ne.mpr (Std.ExtTreeMap.distinct_keys_toList.imp
            fun h heq => h (by rw [heq]; simp))
        apply (List.perm_ext_iff_of_nodup (nodup _) ((nodup n).filter _)).mpr
        rintro ⟨a, b⟩
        rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
          Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
        by_cases ha : a = k
        · subst a
          simp
        · rw [lookup_erase_ne ha]
          simp [ha]
      · intro a b _ _ hab hba
        have hh := hab.2 hba.1
        rw [Std.OrientedOrd.eq_swap, hba.2 hab.1] at hh
        contradiction
    rw [← he]
    apply hins k v _ Std.ExtTreeMap.getElem?_erase_self _ (ih _ hl)
    unfold MapFirstKey
    rw [he, hn, hl]

end Simuliris
