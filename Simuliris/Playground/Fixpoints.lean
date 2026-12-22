/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/playground/fixpoints.v at 669e5f6.
-/
module

public meta import Iris.Std.RocqPorting

/-! Complete lattices with a supplied equivalence and order. -/

@[expose] public section

namespace Simuliris.Playground
universe u v

/-- Non-canonical orders are parameters of the Rocq instances. -/
abbrev PreOrder {L : Type u} (r : L → L → Prop) := @Std.IsPreorder L ⟨r⟩

class AntiSymm {L : Type u} (eq r : L → L → Prop) : Prop where
  antiSymm : ∀ x y, r x y → r y x → eq x y

class IsEquivalence {L : Type u} (r : L → L → Prop) : Prop extends Equivalence r

@[rocq_alias simuliris.playground.fixpoints.Lattice]
class Lattice (L : Type u) (leq : semiOutParam (L → L → Prop)) [HasEquiv.{_,0} L] where
  sup {leq} : (L → Prop) → L
  inf {leq} : (L → Prop) → L
  sup_is_upper_bound {leq} (l : L) (A : L → Prop) : A l → leq l (sup A)
  sup_is_least_upper_bound {leq} (l : L) (A : L → Prop) :
    (∀ l', A l' → leq l' l) → leq (sup A) l
  inf_is_lower_bound {leq} (l : L) (A : L → Prop) : A l → leq (inf A) l
  inf_is_greatest_lower_bound {leq} (l : L) (A : L → Prop) :
    (∀ l', A l' → leq l l') → leq l (inf A)
  lattice_anti_symm {leq} : AntiSymm (· ≈ ·) leq
  lattice_leq_proper {leq} : ∀ x x' y y', x ≈ x' → y ≈ y' → (leq x y ↔ leq x' y')
  lattice_preorder {leq} : PreOrder leq
  lattice_equivalence {leq} : IsEquivalence (L := L) (· ≈ ·)

attribute [rocq_alias simuliris.playground.fixpoints.Build_Lattice] Lattice.mk
attribute [rocq_alias simuliris.playground.fixpoints.sup] Lattice.sup
attribute [rocq_alias simuliris.playground.fixpoints.inf] Lattice.inf
attribute [rocq_alias simuliris.playground.fixpoints.sup_is_upper_bound] Lattice.sup_is_upper_bound
attribute [rocq_alias simuliris.playground.fixpoints.sup_is_least_upper_bound] Lattice.sup_is_least_upper_bound
attribute [rocq_alias simuliris.playground.fixpoints.inf_is_lower_bound] Lattice.inf_is_lower_bound
attribute [rocq_alias simuliris.playground.fixpoints.inf_is_greatest_lower_bound] Lattice.inf_is_greatest_lower_bound
attribute [rocq_alias simuliris.playground.fixpoints.lattice_anti_symm] Lattice.lattice_anti_symm
attribute [rocq_alias simuliris.playground.fixpoints.lattice_leq_proper] Lattice.lattice_leq_proper
attribute [rocq_alias simuliris.playground.fixpoints.lattice_preorder] Lattice.lattice_preorder
attribute [rocq_alias simuliris.playground.fixpoints.lattice_equivalence] Lattice.lattice_equivalence
open Lattice

/-- With no order supplied, choose one by ordinary search for a lattice.
Only this fallback can ignore the order. A specified `leq` can therefore
select either of two lattices over a common carrier. -/
class Lattice.Inferred (L : Type u) (leq : outParam (L → L → Prop)) [HasEquiv.{_,0} L] where
  selected : Lattice L leq

instance {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L] [lat : Lattice L leq] :
    Lattice.Inferred L leq := ⟨lat⟩

@[default_instance]
abbrev Lattice.inferOrder {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L]
    [h : Lattice.Inferred L leq] : Lattice L leq := h.selected

@[rocq_alias simuliris.playground.fixpoints.Mono]
class Mono {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L] [Lattice L leq]
    (f : L → L) : Prop where
  mono (l₁ l₂ : L) : leq l₁ l₂ → leq (f l₁) (f l₂)

attribute [rocq_alias simuliris.playground.fixpoints.Build_Mono] Mono.mk
attribute [rocq_alias simuliris.playground.fixpoints.mono] Mono.mono
open Mono

section LatticeProperties
variable {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L] [lat : Lattice L leq]
local infix:50 " ⪯ " => leq

@[rocq_alias simuliris.playground.fixpoints.top]
def top : L := sup (fun _ => True)

@[rocq_alias simuliris.playground.fixpoints.bot]
def bot : L := inf (fun _ => True)

@[rocq_alias simuliris.playground.fixpoints.meet]
def meet (l₁ l₂ : L) : L := inf (fun l => l ≈ l₁ ∨ l ≈ l₂)

@[rocq_alias simuliris.playground.fixpoints.join]
def join (l₁ l₂ : L) : L := sup (fun l => l ≈ l₁ ∨ l ≈ l₂)

@[rocq_alias simuliris.playground.fixpoints.top_upper_bound]
theorem top_upper_bound (l : L) : l ⪯ top :=
  sup_is_upper_bound _ _ trivial

@[rocq_alias simuliris.playground.fixpoints.bot_lower_bound]
theorem bot_lower_bound (l : L) : bot ⪯ l :=
  inf_is_lower_bound _ _ trivial

@[rocq_alias simuliris.playground.fixpoints.meet_spec]
theorem meet_spec (l l₁ l₂ : L) : l ⪯ meet l₁ l₂ ↔ l ⪯ l₁ ∧ l ⪯ l₂ := by
  have he := lat.lattice_equivalence.toEquivalence
  constructor
  · intro h
    exact ⟨lat.lattice_preorder.le_trans _ _ _ h (inf_is_lower_bound _ _ (.inl (he.refl _))),
      lat.lattice_preorder.le_trans _ _ _ h (inf_is_lower_bound _ _ (.inr (he.refl _)))⟩
  · rintro ⟨h₁, h₂⟩
    apply inf_is_greatest_lower_bound
    rintro k (hk | hk)
    · exact (lat.lattice_leq_proper _ _ _ _ (he.refl l) hk).mpr h₁
    · exact (lat.lattice_leq_proper _ _ _ _ (he.refl l) hk).mpr h₂

@[rocq_alias simuliris.playground.fixpoints.meet_left]
theorem meet_left (l₁ l₂ : L) : meet l₁ l₂ ⪯ l₁ :=
  ((meet_spec _ l₁ l₂).mp (lat.lattice_preorder.le_refl _)).1

@[rocq_alias simuliris.playground.fixpoints.meet_right]
theorem meet_right (l₁ l₂ : L) : meet l₁ l₂ ⪯ l₂ :=
  ((meet_spec _ l₁ l₂).mp (lat.lattice_preorder.le_refl _)).2

@[rocq_alias simuliris.playground.fixpoints.join_spec]
theorem join_spec (l l₁ l₂ : L) : join l₁ l₂ ⪯ l ↔ l₁ ⪯ l ∧ l₂ ⪯ l := by
  have he := lat.lattice_equivalence.toEquivalence
  constructor
  · intro h
    exact ⟨lat.lattice_preorder.le_trans _ _ _ (sup_is_upper_bound _ _ (.inl (he.refl _))) h,
      lat.lattice_preorder.le_trans _ _ _ (sup_is_upper_bound _ _ (.inr (he.refl _))) h⟩
  · rintro ⟨h₁, h₂⟩
    apply sup_is_least_upper_bound
    rintro k (hk | hk)
    · exact (lat.lattice_leq_proper _ _ _ _ hk (he.refl l)).mpr h₁
    · exact (lat.lattice_leq_proper _ _ _ _ hk (he.refl l)).mpr h₂

@[rocq_alias simuliris.playground.fixpoints.join_left]
theorem join_left (l₁ l₂ : L) : l₁ ⪯ join l₁ l₂ :=
  ((join_spec _ l₁ l₂).mp (lat.lattice_preorder.le_refl _)).1

@[rocq_alias simuliris.playground.fixpoints.join_right]
theorem join_right (l₁ l₂ : L) : l₂ ⪯ join l₁ l₂ :=
  ((join_spec _ l₁ l₂).mp (lat.lattice_preorder.le_refl _)).2

@[rocq_alias simuliris.playground.fixpoints.gfp]
def gfp (f : L → L) : L := sup (fun x => x ⪯ f x)

@[rocq_alias simuliris.playground.fixpoints.lfp]
def lfp (f : L → L) : L := inf (fun x => f x ⪯ x)

@[rocq_alias simuliris.playground.fixpoints.gfp_greatest_post_fixpoint]
theorem gfp_greatest_post_fixpoint (f : L → L) (l : L) (h : l ⪯ f l) : l ⪯ gfp f :=
  sup_is_upper_bound _ _ h

@[rocq_alias simuliris.playground.fixpoints.gfp_post_fixpoint]
theorem gfp_post_fixpoint (f : L → L) [Mono f] : gfp f ⪯ f (gfp f) := by
  apply sup_is_least_upper_bound
  intro l hl
  exact lat.lattice_preorder.le_trans _ _ _ hl (mono _ _ (gfp_greatest_post_fixpoint f l hl))

@[rocq_alias simuliris.playground.fixpoints.gfp_pre_fixpoint]
theorem gfp_pre_fixpoint (f : L → L) [Mono f] : f (gfp f) ⪯ gfp f :=
  gfp_greatest_post_fixpoint f _ (mono _ _ (gfp_post_fixpoint f))

@[rocq_alias simuliris.playground.fixpoints.gfp_fixpoint]
theorem gfp_fixpoint (f : L → L) [Mono f] : gfp f ≈ f (gfp f) :=
  lat.lattice_anti_symm.antiSymm _ _ (gfp_post_fixpoint f) (gfp_pre_fixpoint f)

@[rocq_alias simuliris.playground.fixpoints.gfp_strong_coind]
theorem gfp_strong_coind (f : L → L) [Mono f] (l : L)
    (h : l ⪯ f (join l (gfp f))) : l ⪯ gfp f := by
  refine lat.lattice_preorder.le_trans _ _ _ (join_left l (gfp f)) ?_
  apply gfp_greatest_post_fixpoint
  exact (join_spec ..).mpr ⟨h, lat.lattice_preorder.le_trans _ _ _
    (gfp_post_fixpoint f) (mono _ _ (join_right ..))⟩

@[rocq_alias simuliris.playground.fixpoints.mono_paco]
instance mono_paco (l : L) {f : L → L} [Mono f] : Mono (fun l' => join l (f l')) where
  mono x y h := (join_spec ..).mpr ⟨join_left .., lat.lattice_preorder.le_trans _ _ _
    (mono (f := f) x y h) (join_right ..)⟩

@[rocq_alias simuliris.playground.fixpoints.gfp_parametric_coind]
theorem gfp_parametric_coind (f : L → L) [Mono f] (l : L) :
    l ⪯ gfp f ↔ l ⪯ f (gfp (fun l' => join l (f l'))) := by
  let g := fun l' => join l (f l')
  constructor
  · intro h
    refine lat.lattice_preorder.le_trans _ _ _ h ?_
    apply (lat.lattice_leq_proper _ _ _ _ (gfp_fixpoint f)
      (lat.lattice_equivalence.refl (f (gfp g)))).mpr
    apply mono
    apply gfp_greatest_post_fixpoint
    exact lat.lattice_preorder.le_trans _ _ _ (gfp_post_fixpoint f) (join_right ..)
  · intro h
    refine lat.lattice_preorder.le_trans _ _ _ h
      (lat.lattice_preorder.le_trans _ _ _ ?_ (gfp_pre_fixpoint f))
    apply mono
    apply gfp_greatest_post_fixpoint
    refine lat.lattice_preorder.le_trans _ _ _ (gfp_post_fixpoint g) ?_
    exact (join_spec ..).mpr ⟨h, lat.lattice_preorder.le_refl _⟩

@[rocq_alias simuliris.playground.fixpoints.lfp_least_pre_fixpoint]
theorem lfp_least_pre_fixpoint (f : L → L) (l : L) (h : f l ⪯ l) : lfp f ⪯ l :=
  inf_is_lower_bound _ _ h

@[rocq_alias simuliris.playground.fixpoints.lfp_pre_fixpoint]
theorem lfp_pre_fixpoint (f : L → L) [Mono f] : f (lfp f) ⪯ lfp f := by
  apply inf_is_greatest_lower_bound
  intro l hl
  exact lat.lattice_preorder.le_trans _ _ _ (mono _ _ (lfp_least_pre_fixpoint f l hl)) hl

@[rocq_alias simuliris.playground.fixpoints.lfp_post_fixpoint]
theorem lfp_post_fixpoint (f : L → L) [Mono f] : lfp f ⪯ f (lfp f) :=
  lfp_least_pre_fixpoint f _ (mono _ _ (lfp_pre_fixpoint f))

@[rocq_alias simuliris.playground.fixpoints.lfp_fixpoint]
theorem lfp_fixpoint (f : L → L) [Mono f] : lfp f ≈ f (lfp f) :=
  lat.lattice_anti_symm.antiSymm _ _ (lfp_post_fixpoint f) (lfp_pre_fixpoint f)

@[rocq_alias simuliris.playground.fixpoints.lfp_strong_ind]
theorem lfp_strong_ind (f : L → L) [Mono f] (l : L)
    (h : f (meet l (lfp f)) ⪯ l) : lfp f ⪯ l := by
  refine lat.lattice_preorder.le_trans _ _ _ ?_ (meet_left l (lfp f))
  apply lfp_least_pre_fixpoint
  exact (meet_spec ..).mpr ⟨h, lat.lattice_preorder.le_trans _ _ _
    (mono _ _ (meet_right ..)) (lfp_pre_fixpoint f)⟩

@[rocq_alias simuliris.playground.fixpoints.mono_copaco]
instance mono_copaco (l : L) {f : L → L} [Mono f] : Mono (fun l' => meet l (f l')) where
  mono x y h := (meet_spec ..).mpr ⟨meet_left .., lat.lattice_preorder.le_trans _ _ _
    (meet_right ..) (mono (f := f) x y h)⟩

@[rocq_alias simuliris.playground.fixpoints.lfp_parametric_ind]
theorem lfp_parametric_ind (f : L → L) [Mono f] (l : L) :
    lfp f ⪯ l ↔ f (lfp (fun l' => meet l (f l'))) ⪯ l := by
  let g := fun l' => meet l (f l')
  constructor
  · intro h
    refine lat.lattice_preorder.le_trans _ _ _ ?_ h
    apply (lat.lattice_leq_proper _ _ _ _ (lat.lattice_equivalence.refl (f (lfp g)))
      (lfp_fixpoint f)).mpr
    apply mono
    apply lfp_least_pre_fixpoint
    exact lat.lattice_preorder.le_trans _ _ _ (meet_right ..) (lfp_pre_fixpoint f)
  · intro h
    refine lat.lattice_preorder.le_trans _ _ _
      (lat.lattice_preorder.le_trans _ _ _ (lfp_post_fixpoint f) ?_) h
    apply mono
    apply lfp_least_pre_fixpoint
    refine lat.lattice_preorder.le_trans _ _ _ ?_ (lfp_pre_fixpoint g)
    exact (meet_spec ..).mpr ⟨h, lat.lattice_preorder.le_refl _⟩

end LatticeProperties

abbrev impl (P Q : Prop) := P → Q

@[rocq_alias simuliris.playground.fixpoints.Prop_Preorder]
instance propPreorder : PreOrder impl :=
  @Std.IsPreorder.mk Prop ⟨impl⟩ (fun _ => id) (fun _ _ _ h h' p => h' (h p))

@[rocq_alias simuliris.playground.fixpoints.Prop_equiv]
scoped instance propEquiv : HasEquiv.{1,0} Prop := ⟨Iff⟩

@[rocq_alias simuliris.playground.fixpoints.Prop_equivalence]
instance propEquivalence : IsEquivalence (L := Prop) (· ≈ ·) where
  refl _ := Iff.rfl
  symm := Iff.symm
  trans := Iff.trans

@[rocq_alias simuliris.playground.fixpoints.Prop_Lattice]
instance propLattice : Lattice Prop impl where
  sup F := ∃ P, F P ∧ P
  inf F := ∀ P, F P → P
  sup_is_upper_bound P _ hp h := ⟨P, hp, h⟩
  sup_is_least_upper_bound P F h := by
    rintro ⟨Q, hq, h'⟩
    exact h Q hq h'
  inf_is_lower_bound P _ hp h := h P hp
  inf_is_greatest_lower_bound _ _ h hp Q hq := h Q hq hp
  lattice_anti_symm := ⟨fun _ _ h h' => ⟨h, h'⟩⟩
  lattice_leq_proper _ _ _ _ hx hy := imp_congr hx hy
  lattice_preorder := propPreorder
  lattice_equivalence := propEquivalence

abbrev pointwiseRelation (A : Type u) {B : Type v} (R : B → B → Prop) (f g : A → B) :=
  ∀ a, R (f a) (g a)

@[rocq_alias simuliris.playground.fixpoints.pointwise_Preorder]
instance pointwisePreorder (A : Type u) (B : Type v) (R : B → B → Prop) [po : PreOrder R] :
    PreOrder (pointwiseRelation A R) :=
  @Std.IsPreorder.mk (A → B) ⟨pointwiseRelation A R⟩
    (fun f a => po.le_refl (f a)) (fun _ _ _ h h' a => po.le_trans _ _ _ (h a) (h' a))

@[rocq_alias simuliris.playground.fixpoints.pointwise_equiv]
scoped instance pointwiseEquiv (A : Type u) {B : Type v} [HasEquiv.{_,0} B] :
    HasEquiv.{_,0} (A → B) := ⟨pointwiseRelation A (· ≈ ·)⟩

@[rocq_alias simuliris.playground.fixpoints.pointwise_equivalence]
instance pointwiseEquivalence (A : Type u) {B : Type v} [HasEquiv.{_,0} B]
    [he : IsEquivalence (L := B) (· ≈ ·)] : IsEquivalence (L := A → B) (· ≈ ·) where
  refl f a := he.refl (f a)
  symm h a := he.symm (h a)
  trans h h' a := he.trans (h a) (h' a)

@[rocq_alias simuliris.playground.fixpoints.pointwise_anti_symm]
instance pointwiseAntiSymm (A : Type u) (B : Type v) {leq : B → B → Prop} [PreOrder leq]
    [HasEquiv.{_,0} B] [IsEquivalence (L := B) (· ≈ ·)] [ha : AntiSymm (· ≈ ·) leq] :
    AntiSymm (· ≈ ·) (pointwiseRelation A leq) where
  antiSymm f g h h' a := ha.antiSymm (f a) (g a) (h a) (h' a)

@[rocq_alias simuliris.playground.fixpoints.pointwise_Lattice]
instance pointwiseLattice (A : Type u) {B : Type v} {leq : B → B → Prop}
    [HasEquiv.{_,0} B] [lat : Lattice B leq] : Lattice (A → B) (pointwiseRelation A leq) where
  sup F a := sup (fun b => ∃ f, F f ∧ f a = b)
  inf F a := inf (fun b => ∃ f, F f ∧ f a = b)
  sup_is_upper_bound f F hf a := sup_is_upper_bound _ _ ⟨f, hf, rfl⟩
  sup_is_least_upper_bound f F hu a := by
    apply sup_is_least_upper_bound
    rintro b ⟨g, hg, rfl⟩
    exact hu g hg a
  inf_is_lower_bound f F hf a := inf_is_lower_bound _ _ ⟨f, hf, rfl⟩
  inf_is_greatest_lower_bound f F hl a := by
    apply inf_is_greatest_lower_bound
    rintro b ⟨g, hg, rfl⟩
    exact hl g hg a
  lattice_anti_symm :=
    @pointwiseAntiSymm A B leq lat.lattice_preorder _ lat.lattice_equivalence lat.lattice_anti_symm
  lattice_leq_proper x x' y y' hx hy :=
    ⟨fun h a => (lat.lattice_leq_proper _ _ _ _ (hx a) (hy a)).mp (h a),
     fun h a => (lat.lattice_leq_proper _ _ _ _ (hx a) (hy a)).mpr (h a)⟩
  lattice_preorder := @pointwisePreorder A B leq lat.lattice_preorder
  lattice_equivalence := @pointwiseEquivalence A B _ lat.lattice_equivalence

variable {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L] [lat : Lattice L leq]

@[rocq_alias simuliris.playground.fixpoints.lattice_leq]
abbrev latticeLeq {L : Type u} {leq : L → L → Prop} [HasEquiv.{_,0} L] [Lattice L leq] := leq

scoped infix:50 " ⪯ " => latticeLeq

@[rocq_alias simuliris.playground.fixpoints.lfp_mono]
theorem lfp_mono (f g : L → L) [Mono g] (h : f ⪯ g) : lfp f ⪯ lfp g := by
  apply lfp_least_pre_fixpoint
  exact lat.lattice_preorder.le_trans _ _ _ (h _) (lfp_pre_fixpoint g)

@[rocq_alias simuliris.playground.fixpoints.gfp_mono]
theorem gfp_mono (f g : L → L) [Mono f] (h : f ⪯ g) : gfp f ⪯ gfp g := by
  apply gfp_greatest_post_fixpoint
  exact lat.lattice_preorder.le_trans _ _ _ (gfp_post_fixpoint f) (h _)

end Simuliris.Playground
