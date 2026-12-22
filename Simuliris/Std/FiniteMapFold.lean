/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
-/
module

public import Simuliris.Std.Countable
public import Simuliris.Std.FiniteMap
public import Simuliris.Std.FoldOrder

/-! Map and set folds over duplicate-free enumerations, as in stdpp's
`fin_maps.v` and `fin_sets.v`. The weak induction principles expose no
particular visitation order. -/

@[expose] public section

namespace Simuliris
open Iris.Std Stdpp Stdpp.FoldCode

variable {K V B : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]

theorem GMap.ofList_perm [DecidableEq K] (m : GMap K V) {xs : List (K × V)}
    (hp : xs.Perm m.toList) : (PartialMap.ofList xs : GMap K V) = m := by
  have hd : NoDupKeys xs :=
    (hp.symm.map Prod.fst).nodup (LawfulFiniteMap.toList_noDupKeys (m := m))
  apply GMap.ext
  intro k
  apply Option.ext
  intro v
  exact (LawfulFiniteMap.mem_ofList (M := (Std.ExtTreeMap K ·)) hd).symm.trans
    (hp.mem_iff.trans Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some)

-- stdpp/fin_maps.v:106–107,1403–1411. map_to_list uses the trie order of
-- the encoded keys, which can differ from the order of the storage tree.
scoped instance {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [DecidableEq K] [Pos.Countable K] [Pos.Countable V] : Pos.Countable (GMap K V) :=
  .ofLeftInverse (B := List (K × V))
    (fun m => enumerate (Pos.Countable.encode ∘ Prod.fst) m.toList)
    (PartialMap.ofList (M := (Std.ExtTreeMap K ·))) fun m =>
      GMap.ofList_perm m (perm _ _)

namespace GMap

def ExistsEntry (P : K → V → Prop) (m : GMap K V) : Prop :=
  ∃ k v, m[k]? = some v ∧ P k v

theorem map_Exists_to_list (P : K → V → Prop) (m : GMap K V) :
    ExistsEntry P m ↔ ∃ kv ∈ m.toList, P kv.1 kv.2 := by
  constructor
  · rintro ⟨k, v, h, hp⟩
    exact ⟨(k, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h, hp⟩
  · rintro ⟨⟨k, v⟩, h, hp⟩
    exact ⟨k, v, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h, hp⟩

instance (P : K → V → Prop) (m : GMap K V) [∀ k v, Decidable (P k v)] :
    Decidable (ExistsEntry P m) :=
  decidable_of_iff _ (map_Exists_to_list P m).symm

end GMap

variable [FoldCode K]

def mapFold (f : K → V → B → B) (b : B) (m : GMap K V) : B :=
  (enumerate (code ∘ Prod.fst) m.toList).foldr (fun kv => f kv.1 kv.2) b

/-- Every key in the ordered map occurs once, at its path in the positive trie. -/
theorem map_entries_traversal (m : GMap K V) :
    Traversal ((enumerate (code ∘ Prod.fst) m.toList).map (code ∘ Prod.fst)) := by
  apply enumerate_traversal
  rw [← List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
  have hd : (m.toList.map Prod.fst).Nodup := LawfulFiniteMap.toList_noDupKeys (m := m)
  exact (List.nodup_iff_pairwise_ne.mp hd).imp fun h e => h (code_inj e)

omit [Std.LawfulEqOrd K] in
theorem mapFold_eq_of_traversal (f : K → V → B → B) (b : B) (m : GMap K V)
    {xs : List (K × V)} (hp : m.toList.Perm xs) (ht : Traversal (xs.map (code ∘ Prod.fst))) :
    mapFold f b m = xs.foldr (fun kv => f kv.1 kv.2) b := by
  rw [mapFold, enumerate_eq_of_traversal _ hp ht]

theorem map_fold_weak_ind [DecidableEq K] (P : B → GMap K V → Prop) (f : K → V → B → B) (b : B)
    (hemp : P b ∅) (hins : ∀ i x (m : GMap K V) r, m[i]? = none → P r m → P (f i x r) (m.insert i x))
    (m : GMap K V) : P (mapFold f b m) m := by
  unfold mapFold
  have hp := perm (code ∘ Prod.fst) m.toList
  have hd : NoDupKeys (enumerate (code ∘ Prod.fst) m.toList) :=
    (hp.symm.map Prod.fst).nodup (LawfulFiniteMap.toList_noDupKeys (m := m))
  conv => rhs; rw [← GMap.ofList_perm m hp]
  suffices ∀ l : List (K × V), NoDupKeys l →
      P (l.foldr (fun kv => f kv.1 kv.2) b) (PartialMap.ofList l) from
    this _ hd
  intro l hnd
  induction l with
  | nil => exact hemp
  | cons kv l ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hnd
    rw [List.foldr_cons, LawfulPartialMap.ofList_cons, GMap.partialMap_insert]
    apply hins _ _ _ _ _ (ih ht)
    refine LawfulPartialMap.get?_ofList_none (M := (Std.ExtTreeMap K ·)) ?_ ht
    rintro ⟨v, hv⟩
    exact hf (List.mem_map_of_mem (f := Prod.fst) (a := (kv.1, v)) hv)

def setFold (f : K → B → B) (b : B) (s : GSet K) : B :=
  (enumerate code s.toList).foldr f b

theorem set_entries_traversal (s : GSet K) : Traversal ((enumerate code s.toList).map code) := by
  apply enumerate_traversal
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  have hd : s.toList.Nodup := FiniteSet.toList_nodup (m := s)
  exact (List.nodup_iff_pairwise_ne.mp hd).imp fun h e => h (code_inj e)

omit [Std.LawfulEqOrd K] in
theorem setFold_eq_of_traversal (f : K → B → B) (b : B) (s : GSet K)
    {xs : List K} (hp : s.toList.Perm xs) (ht : Traversal (xs.map code)) :
    setFold f b s = xs.foldr f b := by
  rw [setFold, enumerate_eq_of_traversal _ hp ht]

theorem set_fold_ind (P : B → GSet K → Prop) (f : K → B → B) (b : B)
    (hemp : P b ∅) (hins : ∀ i (s : GSet K) r, i ∉ s → P r s → P (f i r) ({i} ∪ s))
    (s : GSet K) : P (setFold f b s) s := by
  unfold setFold
  have hp := perm code s.toList
  have he : (LawfulSet.ofList (enumerate code s.toList) : GSet K) = s := by
    apply LawfulSet.ext
    intro k
    exact LawfulSet.mem_ofList.symm.trans (hp.mem_iff.trans Std.ExtTreeSet.mem_toList)
  conv => rhs; rw [← he]
  suffices ∀ l : List K, l.Nodup → P (l.foldr f b) (LawfulSet.ofList l) from
    this _ (hp.symm.nodup (FiniteSet.toList_nodup (m := s)))
  intro l hnd
  induction l with
  | nil => exact hemp
  | cons k l ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hnd
    rw [List.foldr_cons]
    have he : (LawfulSet.ofList (k :: l) : GSet K) = {k} ∪ LawfulSet.ofList l := by
      apply LawfulSet.ext
      intro j
      rw [← LawfulSet.mem_ofList, List.mem_cons, LawfulSet.mem_union, LawfulSet.mem_singleton,
        ← LawfulSet.mem_ofList]
    rw [he]
    exact hins _ _ _ (mt LawfulSet.mem_ofList.mpr hf) (ih ht)

end Simuliris
