/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Simuliris.Std.FiniteMap

/-! Projection laws for finite-map zip, following stdpp/fin_maps.v:2633–2641. -/

@[expose] public section

namespace Simuliris.GMap
universe u
variable {K : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] {A B : Type u}

abbrev mapZip (m₁ : GMap K A) (m₂ : GMap K B) := Iris.Std.PartialMap.zip.{_,u,u,_} m₁ m₂

@[simp] theorem lookup_mapZip {m₁ : GMap K A} {m₂ : GMap K B} {k : K} :
    (mapZip m₁ m₂)[k]? = (m₁[k]?).bind fun a => (m₂[k]?).map fun b => (a, b) :=
  Iris.Std.LawfulPartialMap.get?_zip.{u,u,_,_} (m₁ := m₁) (m₂ := m₂) (k := k)

theorem fst_mapZip (m₁ : GMap K A) (m₂ : GMap K B)
    (h : ∀ k : K, m₁[k]?.isSome → m₂[k]?.isSome) :
    fmap (@Prod.fst A B) (mapZip m₁ m₂) = m₁ := by
  apply ext
  intro k
  rw [lookup_fmap, lookup_mapZip]
  specialize h k
  cases h₁ : m₁[k]? <;> cases h₂ : m₂[k]? <;> simp_all

theorem snd_mapZip (m₁ : GMap K A) (m₂ : GMap K B)
    (h : ∀ k : K, m₂[k]?.isSome → m₁[k]?.isSome) :
    fmap (@Prod.snd A B) (mapZip m₁ m₂) = m₂ := by
  apply ext
  intro k
  rw [lookup_fmap, lookup_mapZip]
  specialize h k
  cases h₁ : m₁[k]? <;> cases h₂ : m₂[k]? <;> simp_all

theorem mapZip_fst_snd (m : GMap K (A × B)) :
    mapZip (fmap (@Prod.fst A B) m) (fmap (@Prod.snd A B) m) = m :=
  Iris.Std.LawfulPartialMap.zip_fst_snd.{u,u,_,_} (m := m)

@[simp] theorem dom_fmap (f : A → B) (m : GMap K A) : dom (fmap f m) = dom m := by
  apply Iris.Std.LawfulSet.ext
  intro k
  simp

end Simuliris.GMap
