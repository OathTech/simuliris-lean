/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/playground/pure_threadpool_sim.v at 669e5f6.
-/
module

public import Simuliris.Playground.Fixpoints
public import Simuliris.Playground.Language
public import Simuliris.Std.FiniteMap

/-! From a per-thread simulation to preservation of fair termination. -/

@[expose] public section

namespace Simuliris.Playground
open Iris.Std (LawfulSet FiniteSet)
open Iris.Std.LawfulSet GMap FromMathlib.Relation

section FairTerminationPreservation
variable [Λ : Language]
local notation "Rel" => Λ.expr → Λ.expr → Prop

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_inner]
def SimExprInner (outer inner : Rel) (eₜ eₛ : Λ.expr) : Prop :=
  (Λ.val eₜ ∧ ∃ eₛ', StepsNoFork eₛ eₛ' ∧ Λ.val eₛ') ∨
  ((∃ eₜ' Tₜ, Λ.step eₜ eₜ' Tₜ) ∧
    ∀ eₜ' Tₜ, Λ.step eₜ eₜ' Tₜ →
      (Tₜ = [] ∧ inner eₜ' eₛ) ∨
      ∃ eₛ' eₛ'' Tₛ, StepsNoFork eₛ eₛ' ∧ Λ.step eₛ' eₛ'' Tₛ ∧ Tₜ.length = Tₛ.length ∧
        ∀ t s, (t, s) ∈ (eₜ' :: Tₜ).zip (eₛ'' :: Tₛ) → outer t s)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_body]
def SimExprBody (outer : Rel) : Rel := lfp (SimExprInner outer)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr]
def SimExpr : Rel := gfp SimExprBody

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_inner_strong_mono]
theorem simExprInner_strong_mono (outer outer' inner inner' : Rel)
    (ho : outer ⪯ outer') (hi : inner ⪯ inner') :
    SimExprInner outer inner ⪯ SimExprInner outer' inner' := by
  intro t s h
  rcases h with hv | ⟨hcan, hall⟩
  · exact .inl hv
  refine .inr ⟨hcan, ?_⟩
  intro t' ts ht
  rcases hall t' ts ht with ⟨he, hsim⟩ | ⟨s', s'', ss, hnf, hs, hlen, ha⟩
  · exact .inl ⟨he, hi _ _ hsim⟩
  · exact .inr ⟨s', s'', ss, hnf, hs, hlen, fun x y hxy => ho x y (ha x y hxy)⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_inner_mono]
instance simExprInner_mono (outer : Rel) : Mono (SimExprInner outer) where
  mono _ _ h := simExprInner_strong_mono _ _ _ _ ((pointwisePreorder _ _ _).le_refl outer) h

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_body_mono]
instance simExprBody_mono : Mono (SimExprBody (Λ := Λ)) where
  mono f g h := lfp_mono (SimExprInner f) (SimExprInner g)
    (fun inner => simExprInner_strong_mono f g inner inner h ((pointwisePreorder _ _ _).le_refl inner))

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_body_unfold]
theorem simExprBody_unfold (sim : Rel) (eₜ eₛ : Λ.expr) :
    SimExprBody sim eₜ eₛ ↔ SimExprInner sim (SimExprBody sim) eₜ eₛ :=
  lfp_fixpoint (SimExprInner sim) eₜ eₛ

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_unfold]
theorem simExpr_unfold (eₜ eₛ : Λ.expr) : SimExpr eₜ eₛ ↔ SimExprBody SimExpr eₜ eₛ :=
  gfp_fixpoint (SimExprBody (Λ := Λ)) eₜ eₛ

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_fixpoint]
theorem simExpr_fixpoint (eₜ eₛ : Λ.expr) : SimExpr eₜ eₛ ↔ SimExprInner SimExpr SimExpr eₜ eₛ := by
  rw [simExpr_unfold, simExprBody_unfold]
  have hrefl : SimExpr (Λ := Λ) ⪯ SimExpr := (pointwisePreorder _ _ _).le_refl _
  have h : SimExprInner (Λ := Λ) SimExpr (SimExprBody SimExpr) ≈ SimExprInner SimExpr SimExpr :=
    (Lattice.lattice_anti_symm (L := Rel)).antiSymm _ _
      (simExprInner_strong_mono _ _ _ _ hrefl (fun t s => (simExpr_unfold t s).mpr))
      (simExprInner_strong_mono _ _ _ _ hrefl (fun t s => (simExpr_unfold t s).mp))
  exact h eₜ eₛ

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_inv_val]
theorem simExpr_inv_val (eₛ eₜ : Λ.expr) (h : SimExpr eₜ eₛ) (hv : Λ.val eₜ) :
    ∃ eₛ', StepsNoFork eₛ eₛ' ∧ Λ.val eₛ' := by
  rw [simExpr_unfold, simExprBody_unfold] at h
  rcases h with ⟨_, hs⟩ | ⟨hcan, _⟩
  · exact hs
  · exact False.elim (Λ.val_no_step _ hv hcan)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_inv_step]
theorem simExpr_inv_step (eₛ eₜ eₜ' : Λ.expr) (Tₜ : List Λ.expr) (h : SimExpr eₜ eₛ)
    (ht : Λ.step eₜ eₜ' Tₜ) :
    (Tₜ = [] ∧ SimExpr eₜ' eₛ) ∨
    ∃ eₛ' eₛ'' Tₛ, StepsNoFork eₛ eₛ' ∧ Λ.step eₛ' eₛ'' Tₛ ∧ Tₜ.length = Tₛ.length ∧
      ∀ t s, (t, s) ∈ (eₜ' :: Tₜ).zip (eₛ'' :: Tₛ) → SimExpr t s := by
  rw [simExpr_fixpoint] at h
  rcases h with ⟨hv, _⟩ | ⟨_, hall⟩
  · exact False.elim (Λ.val_no_step _ hv ⟨_, _, ht⟩)
  · rcases hall _ _ ht with ⟨rfl, hsim⟩ | hmatch
    · exact .inl ⟨rfl, hsim⟩
    · exact .inr hmatch

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_intro_vals]
theorem simExpr_intro_vals (eₛ eₜ : Λ.expr) (ht : Λ.val eₜ) (hs : Λ.val eₛ) :
    SimExpr eₜ eₛ :=
  (simExpr_fixpoint ..).mpr (.inl ⟨ht, eₛ, ReflTransGen.refl, hs⟩)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_intro_step]
theorem simExpr_intro_step (eₛ eₜ : Λ.expr) (hcan : ∃ eₜ' Tₜ, Λ.step eₜ eₜ' Tₜ)
    (h : ∀ eₜ' Tₜ, Λ.step eₜ eₜ' Tₜ →
      ∃ eₛ' Tₛ, Λ.step eₛ eₛ' Tₛ ∧ Tₛ.length = Tₜ.length ∧
        ∀ t s, (t, s) ∈ (eₜ' :: Tₜ).zip (eₛ' :: Tₛ) → SimExpr t s) :
    SimExpr eₜ eₛ := by
  apply (simExpr_fixpoint ..).mpr
  refine .inr ⟨hcan, ?_⟩
  intro t ts ht
  obtain ⟨s, ss, hs, hlen, hall⟩ := h t ts ht
  exact .inr ⟨eₛ, s, ss, ReflTransGen.refl, hs, hlen.symm, hall⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_intro_stutter_source]
theorem simExpr_intro_stutter_source (eₛ eₜ : Λ.expr) (hcan : ∃ t tf, Λ.step eₜ t tf)
    (h : ∀ t tf, Λ.step eₜ t tf → tf = [] ∧ SimExpr t eₛ) : SimExpr eₜ eₛ :=
  (simExpr_fixpoint ..).mpr (.inr ⟨hcan, fun t tf ht => .inl (h t tf ht)⟩)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_intro_stutter_target]
theorem simExpr_intro_stutter_target (eₛ eₛ' eₜ : Λ.expr) (hf : StepNoFork eₛ eₛ')
    (h : SimExpr eₜ eₛ') : SimExpr eₜ eₛ := by
  rw [simExpr_fixpoint] at h ⊢
  rcases h with ⟨hv, s, hsteps, hs⟩ | ⟨hcan, hall⟩
  · exact .inl ⟨hv, s, ReflTransGen.head hf hsteps, hs⟩
  refine .inr ⟨hcan, ?_⟩
  intro t tf ht
  right
  rcases hall t tf ht with ⟨rfl, hsim⟩ | ⟨s, s', ss, hnf, hs, hl, ha⟩
  · refine ⟨eₛ, eₛ', [], ReflTransGen.refl, hf, rfl, ?_⟩
    intro t' s hmem
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact hsim
  · exact ⟨s, s', ss, ReflTransGen.head hf hnf, hs, hl, ha⟩

/-! ## Thread pool simulation -/

@[rocq_alias simuliris.playground.pure_threadpool_sim.all_values]
def AllValues (O : GSet Nat) (P : Pool Λ) :=
  ∀ i, i ∈ O → ∃ t s, P[i]? = some (t, s) ∧ Λ.val t ∧ Λ.val s

@[rocq_alias simuliris.playground.pure_threadpool_sim.must_step]
def MustStep (post : Pool Λ → Prop) (rec : Pool Λ → GSet Nat → Delays → Prop)
    (P : Pool Λ) (O : GSet Nat) (D : Delays) :=
  DelaysFor P.tgt D →
    (AllValues O P ∧ post P) ∨
    (∃ (P' : Pool Λ) (I : Trace), PoolSteps P.src I P'.src ∧ P'.tgt = P.tgt ∧
      rec P' (O \ ofList I) D) ∨
    ((∃ ts i, PoolStep P.tgt i ts) ∧
      ∀ ts D' i, FairPoolStep P.tgt D i ts D' →
        ∃ (P' : Pool Λ) (I : Trace), P'.tgt = ts ∧ PoolSteps P.src I P'.src ∧
          rec P' (O \ ofList I) D')

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_body]
def SimPoolBody (simPool : Pool Λ → Prop) (P : Pool Λ) :=
  ∀ D, lfp (MustStep simPool) P (threads P.tgt) D

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool]
def SimPool : Pool Λ → Prop := gfp SimPoolBody

@[rocq_alias simuliris.playground.pure_threadpool_sim.must_step_strong_mono]
theorem mustStep_strong_mono (post post' : Pool Λ → Prop)
    (rec rec' : Pool Λ → GSet Nat → Delays → Prop)
    (hp : post ⪯ post') (hr : rec ⪯ rec') : MustStep post rec ⪯ MustStep post' rec' := by
  intro P O D h hd
  rcases h hd with ⟨hv, hpost⟩ | ⟨P', I, hs, he, hrec⟩ | ⟨hcan, hstep⟩
  · exact .inl ⟨hv, hp _ hpost⟩
  · exact .inr (.inl ⟨P', I, hs, he, hr _ _ _ hrec⟩)
  · refine .inr (.inr ⟨hcan, ?_⟩)
    intro ts D' i hs
    obtain ⟨P', I, he, hs', hrec⟩ := hstep ts D' i hs
    exact ⟨P', I, he, hs', hr _ _ _ hrec⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.must_step_mono]
instance mustStep_mono (Φ : Pool Λ → Prop) : Mono (MustStep Φ) where
  mono _ _ h := mustStep_strong_mono _ _ _ _ ((pointwisePreorder _ _ _).le_refl Φ) h

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_mono]
instance simPool_mono : Mono (SimPoolBody (Λ := Λ)) where
  mono f g h P hlfp D := by
    suffices lfp (MustStep f) ⪯ lfp (MustStep g) from this P (threads P.tgt) D (hlfp D)
    apply lfp_mono
    intro r
    exact mustStep_strong_mono f g r r h ((pointwisePreorder _ _ _).le_refl r)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_all]
def SimExprAll (P : Pool Λ) := ∀ t s, (t, s) ∈ P → SimExpr t s

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all]
abbrev LocalAll := lfp (MustStep (SimExprAll (Λ := Λ)))

private theorem projected_lookup {P : Pool Λ} {j : Nat} {t s : Λ.expr}
    (ht : P.tgt[j]? = some t) (hs : P.src[j]? = some s) : P[j]? = some (t, s) := by
  simp only [Pool.tgt, Pool.src, List.getElem?_map] at ht hs
  rcases he : P[j]? with _ | ⟨x, y⟩ <;> simp [he] at ht hs
  exact congrArg some (Prod.ext ht hs)

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_add_values]
theorem localAll_add_values (P : Pool Λ) (O O' : GSet Nat) (D : Delays)
    (hall : LocalAll P O D)
    (hel : ∀ i, i ∈ O' → i ∈ O ∨ ∃ t s, P[i]? = some (t, s) ∧ Λ.val t ∧ Λ.val s) :
    LocalAll P O' D := by
  let R := fun (P : Pool Λ) (O : GSet Nat) (D : Delays) => ∀ O' : GSet Nat,
    (∀ i, i ∈ O' → i ∈ O ∨ ∃ t s, P[i]? = some (t, s) ∧ Λ.val t ∧ Λ.val s) → LocalAll P O' D
  suffices LocalAll ⪯ R from this P O D hall O' hel
  clear P O O' D hall hel
  apply lfp_least_pre_fixpoint
  intro P O D h O' hel
  apply (lfp_fixpoint (MustStep SimExprAll) P O' D).mpr
  intro hd
  rcases h hd with ⟨hv, ha⟩ | ⟨P', I, hs, he, ih⟩ | ⟨hcan, hstep⟩
  · exact .inl ⟨fun i hi => (hel i hi).elim (hv i) id, ha⟩
  · refine .inr (.inl ⟨P', I, hs, he, ih _ ?_⟩)
    intro i hi
    obtain ⟨hi, hn⟩ := mem_diff.mp hi
    rcases hel i hi with ho | ⟨t, s, hlook, ht, hv⟩
    · exact .inl (mem_diff.mpr ⟨ho, hn⟩)
    have hs' := pool_steps_value_preservation s P.src i I P'.src hs hv
      (by simp [Pool.src, hlook])
    have ht' : P'.tgt[i]? = some t := by simp [he, Pool.tgt, hlook]
    exact .inr ⟨t, s, projected_lookup ht' hs', ht, hv⟩
  · refine .inr (.inr ⟨hcan, ?_⟩)
    intro ts D' i hfair
    obtain ⟨P', I, rfl, hs, ih⟩ := hstep ts D' i hfair
    refine ⟨P', I, rfl, hs, ih _ ?_⟩
    intro j hj
    obtain ⟨hj, hn⟩ := mem_diff.mp hj
    rcases hel j hj with ho | ⟨t, s, hlook, ht, hv⟩
    · exact .inl (mem_diff.mpr ⟨ho, hn⟩)
    have hs' := pool_steps_value_preservation s P.src j I P'.src hs hv
      (by simp [Pool.src, hlook])
    obtain ⟨_, _, _, _, _, hstep', _⟩ := hfair
    have ht' := pool_step_value_preservation t P.tgt j i P'.tgt hstep' ht
      (by simp [Pool.tgt, hlook])
    exact .inr ⟨t, s, projected_lookup ht' hs', ht, hv⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_weaken]
theorem localAll_weaken (P : Pool Λ) (O O' : GSet Nat) (D : Delays)
    (h : LocalAll P O D) (hsub : O' ⊆ O) : LocalAll P O' D :=
  localAll_add_values P O O' D h (fun i hi => .inl (hsub i hi))

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_delay_for]
theorem localAll_delay_for (P : Pool Λ) (O : GSet Nat) (D : Delays)
    (h : DelaysFor P.tgt D → LocalAll P O D) : LocalAll P O D := by
  have he := lfp_fixpoint (MustStep SimExprAll) P O D
  exact he.mpr (fun hd => he.mp (h hd) hd)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_all_insert]
theorem simExprAll_insert (P : Pool Λ) (i : Nat) (eₜ eₛ : Λ.expr) (ha : SimExprAll P)
    (h : SimExpr eₜ eₛ) : SimExprAll (P.set i (eₜ, eₛ)) := by
  intro t s hin
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hin
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj <;> cases hj
    exact h
  · exact ha t s (List.mem_of_getElem? hj)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_all_app]
theorem simExprAll_app (P P' : Pool Λ) (ha : SimExprAll P) (ha' : SimExprAll P') :
    SimExprAll (P ++ P') :=
  fun t s h => (List.mem_append.mp h).elim (ha t s) (ha' t s)

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_intro_source]
theorem localAll_intro_source (P P' : Pool Λ) (I : Trace) (O : GSet Nat) (D : Delays)
    (hs : PoolSteps P.src I P'.src) (he : P'.tgt = P.tgt)
    (h : LocalAll P' (O \ ofList I) D) : LocalAll P O D :=
  (lfp_fixpoint (MustStep SimExprAll) P O D).mpr fun _ => .inr (.inl ⟨P', I, hs, he, h⟩)

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_intro_target_and_source]
theorem localAll_intro_target_and_source (P : Pool Λ) (O : GSet Nat) (D : Delays)
    (hcan : ∃ ts i, PoolStep P.tgt i ts)
    (hpost : ∀ ts D' i, DelaysFor P.tgt D → FairPoolStep P.tgt D i ts D' →
      ∃ (P' : Pool Λ) (I : Trace), P'.tgt = ts ∧ PoolSteps P.src I P'.src ∧
        LocalAll P' (O \ ofList I) D') : LocalAll P O D :=
  (lfp_fixpoint (MustStep SimExprAll) P O D).mpr fun hd =>
    .inr (.inr ⟨hcan, fun ts D' i => hpost ts D' i hd⟩)

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_stutter_target]
theorem localAll_stutter_target (P P' : Pool Λ) (I : Trace) (O : GSet Nat) (D : Delays)
    (hs : PoolSteps P.src I P'.src) (he : P'.tgt = P.tgt) (h : LocalAll P' O D) : LocalAll P O D :=
  localAll_intro_source P P' I O D hs he (localAll_weaken _ _ _ _ h diff_subset_left)

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_stutter_target_no_fork]
theorem localAll_stutter_target_no_fork (P : Pool Λ) (j : Nat) (t s s' : Λ.expr)
    (O : GSet Nat) (D : Delays) (hl : P[j]? = some (t, s)) (hs : StepNoFork s s')
    (h : LocalAll (P.set j (t, s')) (O \ {j}) D) : LocalAll P O D := by
  refine localAll_intro_source P (P.set j (t, s')) [j] O D ?_ ?_ ?_
  · simp only [Pool.src, List.map_set]
    apply pool_steps_single
    exact (pool_step_iff ..).mpr ⟨s, s', [], hs, by simp [hl], by simp⟩
  · simp only [Pool.tgt, List.map_set]
    apply Stdpp.list_insert_id
    simp [hl]
  · apply localAll_weaken _ _ _ _ h
    intro i hi
    simpa only [mem_diff, ← mem_ofList, List.mem_singleton, mem_singleton] using hi

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_stutter_target_no_forks]
theorem localAll_stutter_target_no_forks (P : Pool Λ) (j : Nat) (t s s' : Λ.expr)
    (O : GSet Nat) (D : Delays) (hl : P[j]? = some (t, s)) (hs : StepsNoFork s s')
    (h : LocalAll (P.set j (t, s')) O D) : LocalAll P O D := by
  induction hs using ReflTransGen.head_induction_on generalizing P with
  | refl => rwa [Stdpp.list_insert_id hl] at h
  | @head a b hab _ ih =>
    apply localAll_stutter_target_no_fork P j t a b O D hl hab
    refine localAll_weaken _ O _ _ ?_ diff_subset_left
    apply ih
    · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hl).choose
    · rwa [List.set_set]

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_stutter_source']
theorem localAll_stutter_source' (i : Nat) (t t' s : Λ.expr) (P : Pool Λ) (O : GSet Nat)
    (D' : Delays) (ts : List Λ.expr) (hu : ts = P.tgt.set i t') (hl : P[i]? = some (t, s))
    (h : LocalAll (P.set i (t', s)) O D') :
    ∃ (P' : Pool Λ) (I : Trace), P'.tgt = ts ∧ PoolSteps P.src I P'.src ∧
      LocalAll P' (O \ ofList I) D' := by
  refine ⟨P.set i (t', s), [], by simp [hu, Pool.tgt], ?_, localAll_weaken _ _ _ _ h diff_subset_left⟩
  have he : P.src[i]? = some s := by simp [Pool.src, hl]
  rw [show Pool.src (Λ := Λ) (P.set i (t', s)) = P.src.set i s from List.map_set,
    Stdpp.list_insert_id he]
  exact .poolNoSteps _

@[rocq_alias simuliris.playground.pure_threadpool_sim.no_forks_pool_step]
theorem no_forks_pool_step (e e' : Λ.expr) (T : List Λ.expr) (j : Nat)
    (h : StepNoFork e e') (hl : T[j]? = some e) : PoolStep T j (T.set j e') :=
  (pool_step_iff ..).mpr ⟨e, e', [], h, hl, (List.append_nil _).symm⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.no_forks_pool_steps]
theorem no_forks_pool_steps (e e' : Λ.expr) (T : List Λ.expr) (j : Nat)
    (h : StepsNoFork e e') (hl : T[j]? = some e) : ∃ I, PoolSteps T I (T.set j e') := by
  induction h using ReflTransGen.head_induction_on generalizing T with
  | refl => rw [Stdpp.list_insert_id hl]; exact ⟨[], .poolNoSteps _⟩
  | @head a b hab _ ih =>
    have hs := no_forks_pool_step a b T j hab hl
    obtain ⟨I, hi⟩ := ih (T.set j b) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hl).choose)
    rw [List.set_set] at hi
    exact ⟨j :: I, .poolDoSteps _ _ _ _ _ hs hi⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.local_all_not_stuttered]
theorem localAll_not_stuttered (i : Nat) (t t' s s' s'' : Λ.expr) (P : Pool Λ) (O : GSet Nat)
    (D' : Delays) (ts fs ft : List Λ.expr)
    (hu : ts = P.tgt.set i t' ++ ft) (hl : P[i]? = some (t, s)) (hf : StepsNoFork s s')
    (hs : Λ.step s' s'' fs) (hlen : ft.length = fs.length)
    (h : LocalAll (P.set i (t', s'') ++ ft.zip fs) (O \ {i}) D') :
    ∃ (P' : Pool Λ) (I : Trace), P'.tgt = ts ∧ PoolSteps P.src I P'.src ∧
      LocalAll P' (O \ ofList I) D' := by
  have hi : P.src[i]? = some s := by simp [Pool.src, hl]
  obtain ⟨I, hsteps⟩ := no_forks_pool_steps s s' P.src i hf hi
  refine ⟨P.set i (t', s'') ++ ft.zip fs, I ++ [i], ?_, ?_, ?_⟩
  · rw [Pool.tgt, List.map_append, List.map_fst_zip (Nat.le_of_eq hlen), List.map_set, hu]
  · rw [Pool.src, Pool.src, List.map_append, List.map_snd_zip (Nat.le_of_eq hlen.symm), List.map_set]
    refine pool_steps_trans _ _ _ _ _ hsteps (pool_steps_single _ i _ ?_)
    exact (pool_step_iff ..).mpr ⟨s', s'', fs, hs,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).choose, by rw [List.set_set]⟩
  · apply localAll_weaken _ _ _ _ h
    intro j hj
    obtain ⟨hj, hn⟩ := mem_diff.mp hj
    exact mem_diff.mpr ⟨hj, fun he => hn (mem_ofList.mp
      (List.mem_append.mpr (.inr (List.mem_singleton.mpr (mem_singleton.mp he)))))⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_to_pool]
theorem simExpr_to_pool (P : Pool Λ) (h : SimExprAll P) : SimPool P := by
  suffices SimExprAll (Λ := Λ) ⪯ SimPool from this P h
  clear P h
  apply gfp_greatest_post_fixpoint
  suffices ∀ (O : GSet Nat) (D : Delays) (P : Pool Λ), SimExprAll P → O ⊆ threads P.tgt →
      LocalAll P O D from fun P ha D => this _ D P ha subset_refl
  intro O
  induction O using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction with
  | h O ihO =>
    intro D P ha hsub
    by_cases hempty : O = ∅
    · subst O
      apply (lfp_fixpoint (MustStep SimExprAll) P ∅ D).mpr
      exact fun _ => .inl ⟨fun _ hi => (mem_empty hi).elim, ha⟩
    obtain ⟨i, hi⟩ := FiniteSet.set_choose O (mt FiniteSet.size_empty.mp hempty)
    have hlt : O \ {i} ⊂ O := by
      refine ssubset_subset.mpr ⟨diff_subset_left, fun he => ?_⟩
      have hn : i ∈ O \ {i} := he.symm ▸ hi
      exact (mem_diff.mp hn).2 (mem_singleton.mpr rfl)
    obtain ⟨x, hx⟩ := (threads_spec ..).mp (hsub i hi)
    rw [Pool.tgt, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨⟨t, s⟩, hl, rfl⟩ := hx
    have hsim := (simExpr_unfold t s).mp (ha t s (List.mem_of_getElem? hl))
    let R : Rel := fun t s => ∀ P : Pool Λ, SimExprAll P → P[i]? = some (t, s) →
      ∀ D, O ⊆ threads P.tgt → LocalAll P O D
    suffices lfp (SimExprInner SimExpr) ⪯ R from this t s hsim P ha hl D hsub
    clear P ha D hsub hl t s hsim
    apply lfp_strong_ind
    intro t s hinner P ha hl D hsub
    rcases hinner with ⟨ht, s', hs, hv⟩ | ⟨hcan, hall⟩
    · apply localAll_stutter_target_no_forks P i t s s' O D hl hs
      apply localAll_add_values _ (O \ {i})
      · apply ihO _ hlt
        · exact simExprAll_insert _ _ _ _ ha (simExpr_intro_vals s' t ht hv)
        · rw [Pool.tgt, List.map_set]
          exact subset_trans diff_subset_left (subset_trans hsub (threads_update _ _ _))
      · intro j hj
        by_cases he : i = j
        · subst j
          exact .inr ⟨t, s', List.getElem?_set_self (List.getElem?_eq_some_iff.mp hl).choose, ht, hv⟩
        · exact .inl (mem_diff.mpr ⟨hj, mt mem_singleton.mp (Ne.symm he)⟩)
    · have hn : ¬ Λ.val t := fun hv => Λ.val_no_step _ hv hcan
      apply localAll_delay_for
      intro hdom
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
        (hdom i ((activeThreads_spec ..).mpr ⟨t, by simp [Pool.tgt, hl], hn⟩))
      clear hdom
      revert D P
      induction d using Nat.strongRecOn with
      | ind d ihd =>
        intro P ha hl D hsub hd
        apply localAll_intro_target_and_source
        · obtain ⟨u, tf, hs⟩ := hcan
          exact ⟨P.tgt.set i u ++ tf, i, (pool_step_iff ..).mpr
            ⟨t, u, tf, hs, by simp [Pool.tgt, hl], rfl⟩⟩
        intro ts D' j _ hfair
        obtain ⟨x, x', tf, hstep, hj, hu, hdecr⟩ := fair_pool_step_inv _ _ _ _ _ hfair
        by_cases he : i = j
        · subst j
          simp only [Pool.tgt, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hj
          subst x
          rcases hall x' tf hstep with ⟨rfl, hpair⟩ | ⟨s', s'', ss, hf, hs, hlen, hsims⟩
          · have left := meet_left R (lfp (SimExprInner SimExpr))
            have right := meet_right R (lfp (SimExprInner SimExpr))
            have ih := left x' s hpair
            have hsim := (simExpr_unfold x' s).mpr (right x' s hpair)
            rw [List.append_nil] at hu
            apply localAll_stutter_source' i t x' s P O D' ts hu hl
            refine ih _ (simExprAll_insert _ _ _ _ ha hsim)
              (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hl).choose) D' ?_
            rw [Pool.tgt, List.map_set]
            exact subset_trans hsub (threads_update _ _ _)
          · apply localAll_not_stuttered i t x' s s' s'' P O D' ts ss tf hu hl hf hs hlen
            apply ihO _ hlt
            · apply simExprAll_app
              · exact simExprAll_insert _ _ _ _ ha (hsims _ _ (by simp))
              · exact fun a b hm => hsims a b (List.mem_cons.mpr (.inr hm))
            · rw [Pool.tgt, List.map_append, List.map_set]
              exact subset_trans diff_subset_left (subset_trans hsub
                (subset_trans (threads_update _ _ _) (threads_weaken _ _)))
        · rw [Pool.tgt, List.getElem?_map, Option.map_eq_some_iff] at hj
          obtain ⟨⟨u, v⟩, huj, rfl⟩ := hj
          have hsim := ha u v (List.mem_of_getElem? huj)
          obtain ⟨m, rfl, hm⟩ := hdecr i d he hd
          rcases simExpr_inv_step v u x' tf hsim hstep with
            ⟨rfl, hsim'⟩ | ⟨v', v'', ss, hf, hs, hlen, hsims⟩
          · rw [List.append_nil] at hu
            apply localAll_stutter_source' j u x' v P O D' ts hu huj
            refine ihd m (Nat.lt_succ_self _) _ (simExprAll_insert _ _ _ _ ha hsim') ?_ D' ?_ hm
            · rwa [List.getElem?_set_ne (Ne.symm he)]
            · rw [Pool.tgt, List.map_set]
              exact subset_trans hsub (threads_update _ _ _)
          · apply localAll_not_stuttered j u x' v v' v'' P O D' ts ss tf hu huj hf hs hlen
            apply localAll_weaken _ O _ _ _ diff_subset_left
            refine ihd m (Nat.lt_succ_self _) _ ?_ ?_ D' ?_ hm
            · apply simExprAll_app
              · exact simExprAll_insert _ _ _ _ ha (hsims _ _ (by simp))
              · exact fun a b hmem => hsims a b (List.mem_cons.mpr (.inr hmem))
            · rw [List.getElem?_append_left, List.getElem?_set_ne (Ne.symm he), hl]
              rw [List.length_set]
              exact (List.getElem?_eq_some_iff.mp hl).choose
            · rw [Pool.tgt, List.map_append, List.map_set]
              exact subset_trans hsub (subset_trans (threads_update _ _ _) (threads_weaken _ _))

@[rocq_alias simuliris.playground.pure_threadpool_sim.pool_steps_concat]
theorem pool_steps_concat (T : List Λ.expr) (I : Trace) (T' : List Λ.expr)
    (J : Trace) (T'' : List Λ.expr) (h : PoolSteps T I T') (h' : PoolSteps T' J T'') :
    PoolSteps T (I ++ J) T'' := by
  induction h with
  | poolNoSteps => exact h'
  | poolDoSteps _ _ _ _ _ hp _ ih => exact .poolDoSteps _ _ _ _ _ hp (ih h')

@[rocq_alias simuliris.playground.pure_threadpool_sim.no_magic_values_step]
theorem no_magic_values_step (i : Nat) (T : List Λ.expr) (j : Nat) (T' : List Λ.expr)
    (h : PoolStep T j T') (ha : i ∈ activeThreads T) (hn : i ∉ activeThreads T') : i = j := by
  obtain ⟨e, e', tf, hs, hl, rfl⟩ := (pool_step_iff ..).mp h
  obtain ⟨x, hx, hv⟩ := (activeThreads_spec ..).mp ha
  by_cases he : i = j
  · exact he
  apply False.elim ∘ hn
  refine (activeThreads_spec ..).mpr ⟨x, ?_, hv⟩
  rw [List.getElem?_append_left, List.getElem?_set_ne (Ne.symm he), hx]
  rw [List.length_set]
  exact (List.getElem?_eq_some_iff.mp hx).choose

@[rocq_alias simuliris.playground.pure_threadpool_sim.no_magic_values_steps]
theorem no_magic_values_steps (i : Nat) (T : List Λ.expr) (I : Trace) (T' : List Λ.expr)
    (h : PoolSteps T I T') (ha : i ∈ activeThreads T) (hn : i ∉ activeThreads T') :
    i ∈ (ofList I : GSet Nat) := by
  induction h with
  | poolNoSteps => contradiction
  | poolDoSteps T T' T'' j I hp _ ih =>
    apply mem_ofList.mp
    by_cases h : i ∈ activeThreads T'
    · exact List.mem_cons.mpr (.inr (mem_ofList.mpr (ih h hn)))
    · exact List.mem_cons.mpr (.inl (no_magic_values_step i T j T' hp ha h))

@[rocq_alias simuliris.playground.pure_threadpool_sim.lookup_pool]
theorem lookup_pool (P : Pool Λ) (j : Nat) (t s : Λ.expr)
    (ht : P.tgt[j]? = some t) (hs : P.src[j]? = some s) : P[j]? = some (t, s) :=
  projected_lookup ht hs

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_unfold_fair_div]
theorem simPool_unfold_fair_div (P : Pool Λ) (D : Delays) (hf : FairDiv P.tgt D)
    (hp : SimPool P) :
    ∃ (P' : Pool Λ) (D' : Delays) (I : Trace), SimPool P' ∧ FairDiv P'.tgt D' ∧ PoolSteps P.src I P'.src ∧
      AllValues (threads P.src \ ofList I) P' ∧
      FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) (threads P.src) ⊆ ofList I := by
  have hl := (gfp_fixpoint (SimPoolBody (Λ := Λ)) P).mp hp D
  rw [threads_src_tgt] at hl
  let R := fun (P : Pool Λ) (O : GSet Nat) (D : Delays) =>
    FairDiv P.tgt D → ∃ (P' : Pool Λ) (D' : Delays) (I : Trace), SimPool P' ∧ FairDiv P'.tgt D' ∧
      PoolSteps P.src I P'.src ∧ AllValues (O \ ofList I) P' ∧
      FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) O ⊆ ofList I
  suffices lfp (MustStep SimPool) ⪯ R from this P _ D hl hf
  clear P D hp hl hf
  apply lfp_least_pre_fixpoint
  intro P O D h hf
  cases hf with
  | step i ts D' hstep hd hf =>
    -- Both step cases concatenate a source prefix with the induction trace.
    have extend (P' : Pool Λ) (I : Trace) (E : Delays) (hs : PoolSteps P.src I P'.src)
        (ih : R P' (O \ ofList I) E) (hf' : FairDiv P'.tgt E) :
        ∃ (P'' : Pool Λ) (D'' : Delays) (I' : Trace), SimPool P'' ∧ FairDiv P''.tgt D'' ∧ PoolSteps P.src I' P''.src ∧
          AllValues (O \ ofList I') P'' ∧
          FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) O ⊆ ofList I' := by
      obtain ⟨P'', D'', J, hp, hfair, hs', hv, hfilter⟩ := ih hf'
      refine ⟨P'', D'', I ++ J, hp, hfair, pool_steps_concat _ _ _ _ _ hs hs', ?_, ?_⟩
      · intro j hj
        apply hv j
        simp only [mem_diff, ← mem_ofList, List.mem_append] at hj ⊢
        grind only
      · intro j hj
        obtain ⟨ho, ha⟩ := (FiniteSet.mem_filter _ _ _).mp hj
        apply mem_ofList.mp
        apply List.mem_append.mpr
        by_cases hmem : j ∈ (ofList I : GSet Nat)
        · exact .inl (mem_ofList.mpr hmem)
        by_cases hact : j ∈ activeThreads P'.src
        · exact .inr (mem_ofList.mpr (hfilter j ((FiniteSet.mem_filter _ _ _).mpr
            ⟨mem_diff.mpr ⟨ho, hmem⟩, decide_eq_true hact⟩)))
        · exact .inl (mem_ofList.mpr (no_magic_values_steps j _ _ _ hs (of_decide_eq_true ha) hact))
    rcases h hd with ⟨hv, hp⟩ | ⟨P', I, hs, he, ih⟩ | ⟨_, hall⟩
    · refine ⟨P, D, [], hp, .step i ts D' hstep hd hf, .poolNoSteps _, ?_, ?_⟩
      · exact fun j hj => hv j (mem_diff.mp hj).1
      · intro j hj
        obtain ⟨ho, ha⟩ := (FiniteSet.mem_filter _ _ _).mp hj
        obtain ⟨e, hlook, hn⟩ := (activeThreads_spec ..).mp (of_decide_eq_true ha)
        obtain ⟨t, s, hl, _, hs⟩ := hv j ho
        simp only [Pool.src, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hlook
        exact False.elim (hn (hlook ▸ hs))
    · apply extend P' I D hs ih
      rw [he]
      exact .step i ts D' hstep hd hf
    · obtain ⟨P', I, rfl, hs, ih⟩ := hall ts D' i hstep
      exact extend P' I D' hs ih hf

@[rocq_alias simuliris.playground.pure_threadpool_sim.fair_div_must_take_steps]
theorem fair_div_must_take_steps (P P' : Pool Λ) (D : Delays) (I : Trace)
    (hfair : FairDiv P'.tgt D) (hs : PoolSteps P.src I P'.src)
    (hvalues : AllValues (threads P.src \ ofList I) P') : ∃ j, j ∈ I := by
  cases I with
  | cons j I => exact ⟨j, List.mem_cons_self⟩
  | nil =>
    generalize heq : P'.src = T' at hs
    cases hs
    cases hfair with
    | step j _ _ hstep _ _ =>
      obtain ⟨e, e', tf, hp, hlook, _, _⟩ := fair_pool_step_inv _ _ _ _ _ hstep
      obtain ⟨t, s, hl, hv, _⟩ := hvalues j (by
        rw [← heq, ← threads_src_tgt, ofList_nil, diff_empty]
        exact (threads_spec _ _).mpr ⟨_, hlook⟩)
      simp [Pool.tgt, hl] at hlook
      subst e
      exact False.elim (Λ.val_no_step _ hv ⟨_, _, hp⟩)

@[rocq_alias simuliris.playground.pure_threadpool_sim.fair_div_forces_active_source]
theorem fair_div_forces_active_source (P P' : Pool Λ) (D : Delays) (I : Trace)
    (hfair : FairDiv P'.tgt D) (hs : PoolSteps P.src I P'.src)
    (hvalues : AllValues (threads P.src \ ofList I) P') : ∃ j, j ∈ activeThreads P.src := by
  obtain ⟨i, hi⟩ := fair_div_must_take_steps P P' D I hfair hs hvalues
  generalize heq : P'.src = T' at hs
  cases hs with
  | poolNoSteps => contradiction
  | poolDoSteps _ _ _ j _ hp _ =>
    obtain ⟨e, e', tf, hstep, hlook, _⟩ := (pool_step_iff ..).mp hp
    exact ⟨j, (activeThreads_spec ..).mpr
      ⟨e, hlook, fun hv => Λ.val_no_step _ hv ⟨e', tf, hstep⟩⟩⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_val_or_step]
theorem simPool_val_or_step (P : Pool Λ) (D : Delays) (hfair : FairDiv P.tgt D) (hp : SimPool P) :
    ∃ (P' : Pool Λ) (D' : Delays) (I : Trace), SimPool P' ∧ FairDiv P'.tgt D' ∧
      PoolSteps P.src I P'.src ∧ ∅ ⊂ activeThreads P.src ∧ activeThreads P.src ⊆ ofList I := by
  obtain ⟨P', D', I, hp', hf', hs, hv, hfilter⟩ := simPool_unfold_fair_div P D hfair hp
  refine ⟨P', D', I, hp', hf', hs, ?_⟩
  have heq : FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) (threads P.src) =
      activeThreads P.src := by
    apply LawfulSet.ext
    intro j
    rw [FiniteSet.mem_filter, decide_eq_true_eq, threads_spec, activeThreads_spec]
    exact ⟨And.right, fun ⟨e, h, hn⟩ => ⟨⟨e, h⟩, e, h, hn⟩⟩
  rw [heq] at hfilter
  refine ⟨ssubset_subset.mpr ⟨empty_subset, ?_⟩, hfilter⟩
  obtain ⟨j, hj⟩ := fair_div_forces_active_source P P' D' I hf' hs hv
  exact fun he => mem_empty (he.symm ▸ hj)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_fair_div_alt]
theorem simPool_fair_div_alt (P : Pool Λ) (D : Delays)
    (hfair : FairDiv P.tgt D) (hp : SimPool P) : FairDivAlt P.src := by
  refine FairDivAlt.coinduct
    (fun T => ∃ (P : Pool Λ) (D : Delays), T = P.src ∧ FairDiv P.tgt D ∧ SimPool P)
    ?_ P.src ⟨P, D, rfl, hfair, hp⟩
  rintro _ ⟨Q, E, rfl, hf, hq⟩
  obtain ⟨Q', E', I, hq', hf', hs, hsub⟩ := simPool_val_or_step Q E hf hq
  exact ⟨Q'.src, I, hs, hsub, Q', E', rfl, hf', hq'⟩

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_pool_preserves_fair_termination]
theorem simPool_preserves_fair_termination (P : Pool Λ) (D : Delays)
    (hfair : FairDiv P.tgt D) (hp : SimPool P) : ∃ D, FairDiv P.src D :=
  (fair_div_iff _).mp (simPool_fair_div_alt P D hfair hp)

@[rocq_alias simuliris.playground.pure_threadpool_sim.sim_expr_all_preserves_fair_termination]
theorem simExprAll_preserves_fair_termination (P : Pool Λ) (D : Delays)
    (hfair : FairDiv P.tgt D) (ha : SimExprAll P) : ∃ D, FairDiv P.src D :=
  simPool_preserves_fair_termination P D hfair (simExpr_to_pool P ha)

end FairTerminationPreservation
end Simuliris.Playground
