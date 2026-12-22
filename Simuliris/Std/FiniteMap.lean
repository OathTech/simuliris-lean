/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Iris.Std.HeapInstances
public import Iris.Std.GenSetsInstances

/-! Finite maps and sets for the uses of stdpp in Simuliris. -/

@[expose] public section

namespace Simuliris

/-- Rocq strings can contain arbitrary bytes, including invalid UTF-8. -/
abbrev Ident := List UInt8

def Ident.ofString (s : String) : Ident := s.toUTF8.data.toList

abbrev GMap (K : Type _) [Ord K] (V : Type _) := Std.ExtTreeMap K V
abbrev GSet (K : Type _) [Ord K] := Std.ExtTreeSet K

namespace GMap

variable {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]

/-- The lookup-based predicate of stdpp/fin_maps.v:135–136. -/
abbrev Forall (P : K → V → Prop) (m : GMap K V) := ∀ k v, m[k]? = some v → P k v

/-- stdpp and Iris map union prefer the left entry on a collision. -/
abbrev union (xs ys : GMap K V) : GMap K V := Iris.Std.PartialMap.union xs ys

scoped infixl:65 " ∪ₘ " => Simuliris.GMap.union

@[simp] theorem lookup_union {xs ys : GMap K V} {k : K} :
    (xs ∪ₘ ys)[k]? = xs[k]?.orElse (fun _ => ys[k]?) :=
  Iris.Std.LawfulPartialMap.get?_union (m₁ := xs) (m₂ := ys) (k := k)

abbrev dom (m : GMap K V) : GSet K := Iris.Std.FiniteMap.dom_set m

@[simp] theorem mem_dom {m : GMap K V} {k : K} :
    k ∈ dom m ↔ m[k]?.isSome :=
  Iris.Std.LawfulFiniteMap.mem_dom_set (m := m) (k := k)

theorem ext {xs ys : GMap K V} (h : ∀ k : K, xs[k]? = ys[k]?) : xs = ys :=
  Std.ExtTreeMap.ext_getElem? h

theorem lookup_insert_ne {m : GMap K V} {k j : K} {v : V} (hne : j ≠ k) :
    (m.insert k v)[j]? = m[j]? := by
  rw [Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (mt Std.LawfulEqOrd.compare_eq_iff_eq.mp (Ne.symm hne))]

abbrev filter (p : K → V → Bool) (m : GMap K V) : GMap K V := Iris.Std.PartialMap.filter p m

theorem lookup_filter {p : K → V → Bool} {m : GMap K V} {k : K} :
    (filter p m)[k]? = m[k]?.filter (p k) := by
  change Iris.Std.get? (filter p m) k = _
  rw [filter, Iris.Std.LawfulPartialMap.get?_filter]
  change m[k]?.bind _ = _
  cases m[k]? <;> simp [Option.filter]

theorem lookup_filter_some {p : K → V → Bool} {m : GMap K V} {k : K} {v : V} :
    (filter p m)[k]? = some v ↔ m[k]? = some v ∧ p k v := by
  rw [lookup_filter, Option.filter_eq_some_iff]

abbrev ofSet (v : V) (s : GSet K) : GMap K V := Iris.Std.FiniteMap.ofSet v s

theorem lookup_ofSet_of_mem [DecidableEq K] {s : GSet K} {k : K} {v : V} (h : k ∈ s) :
    (ofSet v s)[k]? = some v :=
  Iris.Std.LawfulFiniteMap.get?_ofSet_of_mem (M := (Std.ExtTreeMap K ·)) h

theorem lookup_erase_ne {m : GMap K V} {k j : K} (hne : j ≠ k) :
    (m.erase k)[j]? = m[j]? := by
  rw [Std.ExtTreeMap.getElem?_erase,
    ite_eq_right (mt Std.LawfulEqOrd.compare_eq_iff_eq.mp (Ne.symm hne))]

theorem erase_erase (m : GMap K V) (k j : K) :
    (m.erase k).erase j = (m.erase j).erase k := by
  apply ext
  intro x
  simp only [Std.ExtTreeMap.getElem?_erase]
  split <;> split <;> rfl

theorem erase_insert_ne (m : GMap K V) (k j : K) (v : V) (hne : k ≠ j) :
    (m.insert k v).erase j = (m.erase j).insert k v := by
  apply ext
  intro x
  by_cases hx : x = k
  · subst x
    rw [lookup_erase_ne hne, Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
  · rw [lookup_insert_ne hx, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_erase,
      lookup_insert_ne hx]

theorem insert_erase (m : GMap K V) (k : K) (v : V) :
    (m.erase k).insert k v = m.insert k v := by
  apply ext
  intro x
  by_cases hx : x = k
  · subst x
    simp
  · rw [lookup_insert_ne hx, lookup_insert_ne hx, lookup_erase_ne hx]

theorem erase_union (m n : GMap K V) (k : K) :
    (m ∪ₘ n).erase k = m.erase k ∪ₘ n.erase k := by
  apply ext
  intro x
  by_cases hx : x = k
  · subst x
    simp
  · rw [lookup_erase_ne hx, lookup_union, lookup_union, lookup_erase_ne hx, lookup_erase_ne hx]

@[simp] theorem union_empty_right (m : GMap K V) : m ∪ₘ ∅ = m :=
  Iris.Std.LawfulPartialMap.union_empty_right (m := m)

@[simp] theorem union_empty_left (m : GMap K V) : ∅ ∪ₘ m = m :=
  Iris.Std.LawfulPartialMap.union_empty_left (m := m)

theorem singleton_union (k : K) (v : V) (m : GMap K V) :
    (∅ : GMap K V).insert k v ∪ₘ m = m.insert k v := by
  apply ext
  intro j
  by_cases h : j = k
  · subst j
    simp
  · rw [lookup_union, lookup_insert_ne h, lookup_insert_ne h]
    rfl

theorem lookup_insert_some {m : GMap K V} {k j : K} {w v : V} :
    (m.insert k v)[j]? = some w ↔ (j = k ∧ w = v) ∨ (j ≠ k ∧ m[j]? = some w) := by
  by_cases h : j = k
  · subst j
    simp [eq_comm]
  · rw [lookup_insert_ne h]
    simp [h]

omit [Std.LawfulEqOrd K] in
theorem disjoint_spec (m n : GMap K V) :
    Iris.Std.PartialMap.disjoint m n ↔ ∀ k : K, ∀ v w : V, m[k]? = some v → n[k]? = some w → False := by
  change (∀ k : K, ¬ (m[k]?.isSome ∧ n[k]?.isSome)) ↔ _
  simp only [Option.isSome_iff_exists]
  constructor
  · exact fun h k v w hv hw => h k ⟨⟨v, hv⟩, w, hw⟩
  · rintro h k ⟨⟨v, hv⟩, w, hw⟩
    exact h k v w hv hw

theorem lookup_union_some_raw {m n : GMap K V} {k : K} {v : V} :
    (m ∪ₘ n)[k]? = some v ↔ m[k]? = some v ∨ (m[k]? = none ∧ n[k]? = some v) := by
  rw [lookup_union]
  cases m[k]? <;> simp

theorem lookup_union_some {m n : GMap K V} {k : K} {v : V}
    (hd : Iris.Std.PartialMap.disjoint m n) :
    (m ∪ₘ n)[k]? = some v ↔ m[k]? = some v ∨ n[k]? = some v := by
  rw [lookup_union]
  cases h : m[k]? with
  | none => simp
  | some w =>
    have hn : n[k]? ≠ some v := (disjoint_spec m n).mp hd k w v h
    simp [hn]

theorem partialMap_insert (m : GMap K V) (k : K) (v : V) :
    Iris.Std.insert m k v = m.insert k v := by
  apply ext
  intro j
  change (m.alter k (fun _ => some v))[j]? = _
  simp only [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_insert]

theorem partialMap_delete (m : GMap K V) (k : K) :
    Iris.Std.delete m k = m.erase k := by
  apply ext
  intro j
  change (m.alter k (fun _ => none))[j]? = _
  simp only [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_erase]

@[elab_as_elim] theorem inductionOn [DecidableEq K] {P : GMap K V → Prop}
    (empty : P ∅) (insert : ∀ i v m, m[i]? = none → P m → P (m.insert i v)) (m : GMap K V) :
    P m := by
  apply Iris.Std.LawfulFiniteMap.induction_on (P := P) empty _ m
  intro i x t ht ih
  rw [partialMap_insert]
  exact insert _ _ _ ht ih

theorem insert_union (k : K) (v : V) (m n : GMap K V) :
    m.insert k v ∪ₘ n = (m ∪ₘ n).insert k v := by
  rw [← partialMap_insert, ← partialMap_insert]
  exact (Iris.Std.LawfulPartialMap.union_insert_left (m₁ := m) (m₂ := n) (i := k) (x := v)).symm

@[simp] theorem erase_insert (m : GMap K V) (k : K) (v : V) :
    (m.insert k v).erase k = m.erase k := by
  apply ext
  intro j
  by_cases h : j = k
  · subst j
    simp
  · rw [lookup_erase_ne h, lookup_erase_ne h, lookup_insert_ne h]

theorem erase_eq_self {m : GMap K V} {k : K} (h : m[k]? = none) : m.erase k = m := by
  apply ext
  intro j
  by_cases he : j = k
  · subst j
    simp [h]
  · exact lookup_erase_ne he

@[simp] theorem erase_idem (m : GMap K V) (k : K) :
    (m.erase k).erase k = m.erase k := erase_eq_self (by simp)

theorem insert_insert_same {m : GMap K V} {k : K} {v w : V} :
    (m.insert k v).insert k w = m.insert k w := by
  simp only [← partialMap_insert]
  exact Iris.Std.LawfulPartialMap.insert_insert_same

theorem insert_id {m : GMap K V} {k : K} {v : V} (h : m[k]? = some v) :
    m.insert k v = m := by
  rw [← partialMap_insert]
  exact Iris.Std.LawfulPartialMap.insert_get? (i := k) h

section Fmap
universe u
variable {W W' : Type u}

abbrev fmap (f : W → W') (m : GMap K W) := Iris.Std.PartialMap.map f m

@[simp] theorem lookup_fmap {f : W → W'} {m : GMap K W} {k : K} :
    (fmap f m)[k]? = m[k]?.map f :=
  Iris.Std.LawfulPartialMap.get?_map (m := m) (f := f) (k := k)

theorem fmap_injective {f : W → W'} (hf : Function.Injective f) :
    Function.Injective (fmap (K := K) f) := by
  intro p q he
  apply ext
  intro k
  apply Option.map_injective hf
  rw [← lookup_fmap, ← lookup_fmap, he]

@[simp] theorem fmap_empty {f : W → W'} :
    fmap f (∅ : GMap K W) = (∅ : GMap K W') :=
  Iris.Std.LawfulPartialMap.map_empty

theorem map_eq_fmap (f : W → W') (m : GMap K W) :
    m.map (fun _ v => f v) = fmap f m := by
  apply ext
  intro k
  rw [Std.ExtTreeMap.getElem?_map, lookup_fmap]

theorem fmap_insert (f : W → W') (m : GMap K W) (k : K) (v : W) :
    fmap f (m.insert k v) = (fmap f m).insert k (f v) := by
  rw [← partialMap_insert, ← partialMap_insert]
  exact Iris.Std.LawfulPartialMap.map_insert

theorem fmap_delete (f : W → W') (m : GMap K W) (k : K) :
    fmap f (m.erase k) = (fmap f m).erase k := by
  rw [← partialMap_delete, ← partialMap_delete]
  exact Iris.Std.LawfulPartialMap.map_delete

@[simp] theorem fmap_singleton {f : W → W'} {k : K} {v : W} :
    fmap f ((∅ : GMap K W).insert k v) = (∅ : GMap K W').insert k (f v) := by
  rw [fmap_insert, fmap_empty]

end Fmap

variable {K' : Type _} [Ord K'] [Std.TransOrd K'] [Std.LawfulEqOrd K']

abbrev kmap (f : K → K') (m : GMap K V) : GMap K' V := Iris.Std.FiniteMap.kmap f m

theorem lookup_kmap_some [DecidableEq K'] {f : K → K'} (hf : Function.Injective f)
    {m : GMap K V} {k' : K'} {v : V} :
    (kmap f m)[k']? = some v ↔ ∃ k : K, f k = k' ∧ m[k]? = some v := by
  have hp : (kmap f m).toList.Perm (m.toList.map fun kv => (f kv.1, kv.2)) :=
    Iris.Std.LawfulFiniteMap.toList_kmap (M' := (Std.ExtTreeMap K' ·)) hf (m := m)
  rw [← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hp.mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨k, w⟩, hw, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨k, rfl, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw⟩
  · rintro ⟨k, rfl, h⟩
    exact ⟨(k, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

theorem lookup_kmap_none [DecidableEq K'] {f : K → K'} (hf : Function.Injective f)
    {m : GMap K V} {k' : K'} :
    (kmap f m)[k']? = none ↔ ∀ k, f k = k' → m[k]? = none := by
  simp only [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists, lookup_kmap_some hf]
  constructor
  · rintro h k he ⟨v, hv⟩
    exact h ⟨v, k, he, hv⟩
  · rintro h ⟨v, k, he, hv⟩
    exact h k he ⟨v, hv⟩

theorem kmap_insert [DecidableEq K'] {f : K → K'} (hf : Function.Injective f)
    (m : GMap K V) (k : K) (v : V) :
    kmap f (m.insert k v) = (kmap f m).insert (f k) v := by
  apply ext
  intro j
  apply Option.ext
  intro w
  rw [lookup_kmap_some hf, lookup_insert_some, lookup_kmap_some hf]
  constructor
  · rintro ⟨i, rfl, h⟩
    rcases lookup_insert_some.mp h with ⟨rfl, he⟩ | ⟨hne, hl⟩
    · exact .inl ⟨rfl, he⟩
    · exact .inr ⟨fun he => hne (hf he), i, rfl, hl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, i, rfl, hl⟩)
    · exact ⟨k, rfl, Std.ExtTreeMap.getElem?_insert_self⟩
    · exact ⟨i, rfl, lookup_insert_some.mpr (.inr ⟨mt (congrArg f) hne, hl⟩)⟩

end GMap
end Simuliris
