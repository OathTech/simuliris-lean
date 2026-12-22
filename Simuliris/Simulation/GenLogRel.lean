/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/gen_log_rel.v at 669e5f6.
-/
module

public import Simuliris.Std.Binders
public import Iris.BI.BigOp.BigSepSet
public import Iris.ProofMode
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Simulation
public import Simuliris.Simulation.Slsls

/-! Logical relations on function tables and on terms under closing substitutions. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI BigSepS GMap
open Iris.Std (LawfulSet PartialMap)

section FixLang
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
local bi PROP

@[rocq_alias simuliris.simulation.gen_log_rel.func_rel]
def funcRel (fnₜ fnₛ : Λ.func) : PROP :=
  iprop(∀ vₜ vₛ π, extRel π vₜ vₛ -∗
    (Λ.applyFunc fnₜ vₜ) ⪯{π} (Λ.applyFunc fnₛ vₛ) {{ extRel π }})

@[rocq_alias simuliris.simulation.gen_log_rel.prog_rel]
def progRel (Pₜ Pₛ : Prog Λ) : PROP :=
  iprop(□ ∀ (f : Ident) fnₛ, ⌜Pₛ[f]? = some fnₛ⌝ →
    ∃ fnₜ, ⌜Pₜ[f]? = some fnₜ⌝ ∗ funcRel fnₜ fnₛ)

@[rocq_alias simuliris.simulation.gen_log_rel.prog_rel_persistent]
instance progRel_persistent {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Pₜ Pₛ : Prog Λ) : Persistent (progRel (PROP := PROP) Pₜ Pₛ) := by
  unfold progRel
  infer_instance

@[rocq_alias simuliris.simulation.gen_log_rel.prog_rel_union]
theorem progRel_union {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Pₜ₁ Pₜ₂ Pₛ₁ Pₛ₂ : Prog Λ) (hd : PartialMap.disjoint Pₜ₁ Pₜ₂) :
    ⊢ progRel Pₜ₁ Pₛ₁ -∗ progRel Pₜ₂ Pₛ₂ -∗ progRel (Pₜ₁ ∪ₘ Pₜ₂) (Pₛ₁ ∪ₘ Pₛ₂) := by
  unfold progRel
  iintro #HP₁ #HP₂ !> %f %fnₛ
  ispecialize HP₁ $$ %f %fnₛ
  rw [lookup_union]
  cases hs : Pₛ₁[f]? with
  | some fnₛ' =>
    iintro %h
    obtain rfl := Option.some.inj h
    icases HP₁ $$ %rfl with ⟨%fnₜ, %ht, Hrel⟩
    iexists fnₜ
    iframe Hrel
    ipureintro
    rw [lookup_union, ht]
    rfl
  | none =>
    iintro %hs₂
    icases HP₂ $$ %f %fnₛ %hs₂ with ⟨%fnₜ, %ht, Hrel⟩
    iexists fnₜ
    iframe Hrel
    ipureintro
    rw [lookup_union]
    cases ht₁ : Pₜ₁[f]? with
    | none => exact ht
    | some fn => exact ((disjoint_spec _ _).mp hd _ _ _ ht₁ ht).elim

@[rocq_alias simuliris.simulation.gen_log_rel.prog_rel_refl_insert]
theorem progRel_refl_insert {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (P : Prog Λ) (fname : Ident) (fnₜ fnₛ : Λ.func) :
    ⊢ □ funcRel fnₜ fnₛ -∗
      □ (∀ (f : Ident) fn, ⌜P[f]? = some fn⌝ -∗ funcRel fn fn) -∗
      progRel (P.insert fname fnₜ) (P.insert fname fnₛ) := by
  unfold progRel
  iintro #He #Hp !> %f %fn
  by_cases h : f = fname
  · subst f
    rw [Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
    iintro %hf
    obtain rfl := Option.some.inj hf
    iexists fnₜ
    iframe He
    ipureintro
    rfl
  · rw [lookup_insert_ne h, lookup_insert_ne h]
    iintro %hf
    iexists fn
    isplitr
    · ipureintro
      exact hf
    iapply Hp $$ %f %fn %hf

/-! Paired closing substitutions, related exactly on the indicated domain. -/

variable (valRel : Λ.val → Λ.val → PROP)

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel]
def substMapRel (X : GSet Ident) (m : GMap Ident (Λ.val × Λ.val)) : PROP :=
  iprop([∗set] x ∈ X, (match m[x]? with
    | some (vₜ, vₛ) => valRel vₜ vₛ
    | none => iprop(False)))

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_pers]
instance substMapRel_pers {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    (X : GSet Ident) (m : GMap Ident (Λ.val × Λ.val)) [∀ t s, Persistent (valRel t s)] :
    Persistent (substMapRel valRel X m) := by
  unfold substMapRel
  apply bigSepS_persistent
  intro x _
  rcases m[x]? with _ | ⟨t, s⟩ <;> infer_instance

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_lookup]
theorem substMapRel_lookup {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    {X : GSet Ident} {m : GMap Ident (Λ.val × Λ.val)} (x : Ident) (hx : x ∈ X) :
    ⊢ substMapRel valRel X m -∗ ∃ t s, ⌜m[x]? = some (t, s)⌝ ∗ valRel t s := by
  unfold substMapRel
  iintro Hrel
  ihave Hrel := bigSepS_elem_of hx $$ Hrel
  cases he : m[x]? with
  | none =>
    icases Hrel with %hf
    contradiction
  | some vs =>
    obtain ⟨t, s⟩ := vs
    iexists t, s
    iframe Hrel
    ipureintro
    rfl

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_dom]
theorem substMapRel_dom {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    [∀ t s, Persistent (valRel t s)] (X : GSet Ident) (m : GMap Ident (Λ.val × Λ.val)) :
    ⊢ substMapRel valRel X m -∗ ⌜X ⊆ dom m⌝ := by
  unfold substMapRel
  rw [(bigSepS_forall (X := X) (hPers := ?_)).to_eq]
  rotate_left
  · intro x
    rcases m[x]? with _ | ⟨t, s⟩ <;> infer_instance
  iintro Hl
  rw [show (X ⊆ dom m) = (∀ x, x ∈ X → x ∈ dom m) from rfl]
  iintro %x %hx
  ispecialize Hl $$ %x %hx
  rw [mem_dom]
  cases m[x]? with
  | some vs => ipureintro; rfl
  | none => icases Hl with %hf; contradiction

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_weaken]
theorem substMapRel_weaken {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    (X₁ X₂ : GSet Ident) (m : GMap Ident (Λ.val × Λ.val)) (hx : X₂ ⊆ X₁) :
    ⊢ substMapRel valRel X₁ m -∗ substMapRel valRel X₂ m := by
  unfold substMapRel
  iintro H
  iapply bigSepS_subseteq hx $$ H

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_singleton]
theorem substMapRel_singleton {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    (X : GSet Ident) (x : Ident) (vₜ vₛ : Λ.val) (hx : X ⊆ {x}) :
    ⊢ valRel vₜ vₛ -∗ substMapRel valRel X ((∅ : GMap Ident _).insert x (vₜ, vₛ)) := by
  iintro Hrel
  iapply substMapRel_weaken valRel {x} X _ hx
  unfold substMapRel
  rw [bigSepS_singleton.to_eq, Std.ExtTreeMap.getElem?_insert_self]
  iexact Hrel

@[rocq_alias simuliris.simulation.gen_log_rel.binder_delete_gset]
def binderDeleteGSet (b : Binder) (X : GSet Ident) : GSet Ident :=
  match b with
  | .anon => X
  | .named x => X \ {x}

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_insert]
theorem substMapRel_insert {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    (X : GSet Ident) (x : Binder) (vₜ vₛ : Λ.val) (m : GMap Ident (Λ.val × Λ.val)) :
    ⊢ substMapRel valRel (binderDeleteGSet x X) m -∗ valRel vₜ vₛ -∗
      substMapRel valRel X (binderInsert x (vₜ, vₛ) m) := by
  iintro Hmap Hval
  cases x with
  | anon =>
    simp only [binderDeleteGSet, binderInsert]
    iexact Hmap
  | named x =>
    simp only [binderDeleteGSet, binderInsert, substMapRel]
    iapply bigSepS_delete_elim (x := x) $$ [Hval] [Hmap]
    · rw [Std.ExtTreeMap.getElem?_insert_self]
      iexact Hval
    · iapply bigSepS_impl $$ Hmap
      iintro !> %y %hy
      have hne : y ≠ x := fun h => (LawfulSet.mem_diff.mp hy).2 (LawfulSet.mem_singleton.mpr h)
      rw [lookup_insert_ne hne]
      iintro H
      iexact H

@[rocq_alias simuliris.simulation.gen_log_rel.subst_map_rel_empty]
theorem substMapRel_empty {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP)
    (m : GMap Ident (Λ.val × Λ.val)) : ⊢ substMapRel valRel ∅ m := by
  unfold substMapRel
  iapply bigSepS_empty.mpr
  itrivial

/-! The open-term relation takes its own value relation and thread ownership.
A single simulation instance may support several such choices. -/

variable (threadOwn : ThreadId → PROP)

@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel]
def genLogRel (eₜ eₛ : Λ.expr) : PROP :=
  iprop(□ ∀ π (m : GMap Ident (Λ.val × Λ.val)),
    substMapRel valRel (Λ.freeVars eₜ ∪ Λ.freeVars eₛ) m -∗
    threadOwn π -∗
    (Λ.substMap (fmap (@Prod.fst Λ.val Λ.val) m) eₜ) ⪯{π} (Λ.substMap (fmap (@Prod.snd Λ.val Λ.val) m) eₛ)
      {{ fun t s => iprop(threadOwn π ∗ valRel t s) }})

@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel_persistent]
instance genLogRel_persistent {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP) (threadOwn : ThreadId → PROP)
    (eₜ eₛ : Λ.expr) : Persistent (genLogRel valRel threadOwn eₜ eₛ) := by
  unfold genLogRel
  infer_instance

@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel_closed_1]
theorem genLogRel_closed_1 {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP) (threadOwn : ThreadId → PROP)
    (eₜ eₛ : Λ.expr) (π : ThreadId) (hc : Λ.freeVars eₜ ∪ Λ.freeVars eₛ = ∅) :
    genLogRel valRel threadOwn eₜ eₛ ⊢
      threadOwn π -∗ eₜ ⪯{π} eₛ {{ fun t s => iprop(threadOwn π ∗ valRel t s) }} := by
  unfold genLogRel
  iintro #Hrel
  ispecialize Hrel $$ %π %(∅ : GMap Ident (Λ.val × Λ.val))
  simp only [fmap_empty, substMap_empty, hc]
  iapply Hrel
  iapply substMapRel_empty

@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel_closed]
theorem genLogRel_closed {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP) (threadOwn : ThreadId → PROP)
    (eₜ eₛ : Λ.expr) (hc : Λ.freeVars eₜ ∪ Λ.freeVars eₛ = ∅) :
    genLogRel valRel threadOwn eₜ eₛ ⊣⊢
      □ ∀ π, threadOwn π -∗ eₜ ⪯{π} eₛ {{ fun t s => iprop(threadOwn π ∗ valRel t s) }} := by
  constructor
  · iintro #Hrel !> %π
    iapply genLogRel_closed_1 valRel threadOwn eₜ eₛ π hc $$ Hrel
  · unfold genLogRel
    iintro #Hsim !> %π %xs _
    have hₜ : Λ.freeVars eₜ = ∅ := by
      apply LawfulSet.ext
      intro x
      have hx := congrArg (fun X => x ∈ X) hc
      simp only [LawfulSet.mem_union, LawfulSet.mem_empty, eq_iff_iff] at hx ⊢
      grind only
    have hₛ : Λ.freeVars eₛ = ∅ := by
      apply LawfulSet.ext
      intro x
      have hx := congrArg (fun X => x ∈ X) hc
      simp only [LawfulSet.mem_union, LawfulSet.mem_empty, eq_iff_iff] at hx ⊢
      grind only
    rw [substMap_closed _ _ hₜ, substMap_closed _ _ hₛ]
    iapply Hsim

@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel_singleton]
theorem genLogRel_singleton {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP) (threadOwn : ThreadId → PROP)
    (eₜ eₛ : Λ.expr) (vₜ vₛ : Λ.val) (arg : Ident) (π : ThreadId)
    (h : Λ.freeVars eₜ ∪ Λ.freeVars eₛ ⊆ {arg}) :
    ⊢ genLogRel valRel threadOwn eₜ eₛ -∗ valRel vₜ vₛ -∗ threadOwn π -∗
      (Λ.substMap ((∅ : GMap Ident _).insert arg vₜ) eₜ) ⪯{π}
      (Λ.substMap ((∅ : GMap Ident _).insert arg vₛ) eₛ)
        {{ fun t s => iprop(threadOwn π ∗ valRel t s) }} := by
  unfold genLogRel
  iintro #Hlog Hval Hπ
  ihave Hsim := Hlog $$ %π %((∅ : GMap Ident _).insert arg (vₜ, vₛ)) [Hval] Hπ
  · iapply substMapRel_singleton valRel _ _ _ _ h $$ Hval
  rw [fmap_singleton, fmap_singleton]
  iexact Hsim

/-- A reflexively related default lets the caller use this rule without
proving that the substituted variable occurs in either expression. -/
@[rocq_alias simuliris.simulation.gen_log_rel.gen_log_rel_subst]
theorem genLogRel_subst {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (valRel : Λ.val → Λ.val → PROP) (threadOwn : ThreadId → PROP)
    (x : Ident) (eₜ eₛ : Λ.expr) (dummy : Λ.val) [∀ t s, Persistent (valRel t s)] :
    ⊢ □ valRel dummy dummy -∗
      (□ ∀ vₜ vₛ, valRel vₜ vₛ -∗
        genLogRel valRel threadOwn
          (Λ.substMap ((∅ : GMap Ident _).insert x vₜ) eₜ)
          (Λ.substMap ((∅ : GMap Ident _).insert x vₛ) eₛ)) -∗
      genLogRel valRel threadOwn eₜ eₛ := by
  iintro #Hdummy #Hsim
  unfold genLogRel
  iintro !> %π %xs #Hxs Hπ
  by_cases hx : x ∈ Λ.freeVars eₜ ∪ Λ.freeVars eₛ
  · icases substMapRel_lookup valRel x hx $$ Hxs with ⟨%vₜ, %vₛ, %hv, Hrel⟩
    ispecialize Hsim $$ %vₜ %vₛ Hrel
    ispecialize Hsim $$ %π %xs []
    · iapply substMapRel_weaken $$ Hxs
      rw [freeVars_substMap, freeVars_substMap]
      intro y hy
      rcases LawfulSet.mem_union.mp hy with ht | hs
      · exact LawfulSet.mem_union.mpr (.inl (LawfulSet.mem_diff.mp ht).1)
      · exact LawfulSet.mem_union.mpr (.inr (LawfulSet.mem_diff.mp hs).1)
    rw [substMap_substMap, substMap_substMap, singleton_union, singleton_union]
    have ht : (fmap (@Prod.fst Λ.val Λ.val) xs)[x]? = some vₜ := by rw [lookup_fmap, hv]; rfl
    have hs : (fmap (@Prod.snd Λ.val Λ.val) xs)[x]? = some vₛ := by rw [lookup_fmap, hv]; rfl
    rw [insert_id ht, insert_id hs]
    iapply Hsim $$ Hπ
  · ispecialize Hsim $$ %dummy %dummy
    let m := (∅ : GMap Ident Λ.val).insert x dummy
    rw [substMap_freeVars m ∅ eₜ, substMap_freeVars m ∅ eₛ, substMap_empty, substMap_empty]
    · iapply Hsim $$ Hdummy %π %xs Hxs Hπ
    · intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ LawfulSet.mem_union.mpr (.inr hy))
      exact lookup_insert_ne hne
    · intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ LawfulSet.mem_union.mpr (.inl hy))
      exact lookup_insert_ne hne

end FixLang

end Simuliris
