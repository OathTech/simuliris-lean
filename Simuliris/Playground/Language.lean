/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/playground/language.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.Std.List
public import Simuliris.Std.Relation
public meta import Iris.Std.RocqPorting

/-! The stateless example language with thread pools and fair schedules. -/

@[expose] public section

namespace Simuliris.Playground
open GMap Iris.Std.LawfulSet FromMathlib.Relation
universe u

@[rocq_alias simuliris.playground.language.Language]
class Language where
  expr : Type u
  step : expr → expr → List expr → Prop
  val : expr → Prop
  isVal (e : expr) : Decidable (val e)
  val_no_step (e : expr) : val e → ¬ ∃ e' efs, step e e' efs

attribute [rocq_alias simuliris.playground.language.Build_Language] Language.mk
attribute [rocq_alias simuliris.playground.language.expr] Language.expr
attribute [rocq_alias simuliris.playground.language.step] Language.step
attribute [rocq_alias simuliris.playground.language.val] Language.val
attribute [rocq_alias simuliris.playground.language.is_val] Language.isVal
attribute [rocq_alias simuliris.playground.language.val_no_step] Language.val_no_step
attribute [reducible, instance] Language.isVal

@[rocq_alias simuliris.playground.language.pool]
abbrev Pool (Λ : Language) := List (Λ.expr × Λ.expr)
@[rocq_alias simuliris.playground.language.trace]
abbrev Trace := List Nat
@[rocq_alias simuliris.playground.language.delays]
abbrev Delays := GMap Nat Nat

abbrev Pool.tgt {Λ : Language} (P : Pool Λ) := P.map Prod.fst
abbrev Pool.src {Λ : Language} (P : Pool Λ) := P.map Prod.snd

section LanguageSetup
variable [Λ : Language]

@[rocq_alias simuliris.playground.language.step_no_fork]
def StepNoFork (e e' : Λ.expr) := Λ.step e e' []

@[rocq_alias simuliris.playground.language.steps_no_fork]
def StepsNoFork (e e' : Λ.expr) := ReflTransGen StepNoFork e e'

@[rocq_alias simuliris.playground.language.threads]
def threads (T : List Λ.expr) : GSet Nat :=
  ofList (List.range T.length)

@[rocq_alias simuliris.playground.language.threads_spec]
theorem threads_spec (T : List Λ.expr) (i : Nat) :
    i ∈ threads T ↔ ∃ e, T[i]? = some e := by
  rw [threads, ← mem_ofList, List.mem_range]
  exact ⟨fun h => ⟨T[i], List.getElem?_eq_getElem h⟩,
    fun ⟨_, h⟩ => (List.getElem?_eq_some_iff.mp h).choose⟩

@[rocq_alias simuliris.playground.language.threads_update]
theorem threads_update (T : List Λ.expr) (i : Nat) (e : Λ.expr) :
    threads T ⊆ threads (T.set i e) := by
  intro j hj
  obtain ⟨e', he⟩ := (threads_spec ..).mp hj
  apply (threads_spec ..).mpr
  by_cases h : i = j
  · subst j
    exact ⟨e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).choose⟩
  · exact ⟨e', (List.getElem?_set_ne h).trans he⟩

@[rocq_alias simuliris.playground.language.threads_weaken]
theorem threads_weaken (T T' : List Λ.expr) : threads T ⊆ threads (T ++ T') := by
  intro j hj
  obtain ⟨e, he⟩ := (threads_spec ..).mp hj
  exact (threads_spec ..).mpr ⟨e,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose).trans he⟩

@[rocq_alias simuliris.playground.language.threads_src_tgt]
theorem threads_src_tgt (P : Pool Λ) : threads P.tgt = threads P.src := by
  simp only [threads, Pool.tgt, Pool.src, List.length_map]

@[rocq_alias simuliris.playground.language.pool_step]
inductive PoolStep : List Λ.expr → Nat → List Λ.expr → Prop where
  | takePoolStep (i : Nat) (tl : List Λ.expr) (e e' : Λ.expr) (tr tf : List Λ.expr) :
      Λ.step e e' tf → i = tl.length →
      PoolStep (tl ++ e :: tr) i (tl ++ e' :: tr ++ tf)

attribute [rocq_alias simuliris.playground.language.take_pool_step] PoolStep.takePoolStep

@[rocq_alias simuliris.playground.language.pool_steps]
inductive PoolSteps : List Λ.expr → Trace → List Λ.expr → Prop where
  | poolNoSteps (T : List Λ.expr) : PoolSteps T [] T
  | poolDoSteps (T T' T'' : List Λ.expr) (i : Nat) (I : Trace) :
      PoolStep T i T' → PoolSteps T' I T'' → PoolSteps T (i :: I) T''

attribute [rocq_alias simuliris.playground.language.pool_no_steps] PoolSteps.poolNoSteps
attribute [rocq_alias simuliris.playground.language.pool_do_steps] PoolSteps.poolDoSteps

@[rocq_alias simuliris.playground.language.pool_step_iff]
theorem pool_step_iff (T : List Λ.expr) (i : Nat) (T' : List Λ.expr) :
    PoolStep T i T' ↔ ∃ e e' tf, Λ.step e e' tf ∧ T[i]? = some e ∧ T' = T.set i e' ++ tf := by
  constructor
  · rintro ⟨_, tl, e, e', tr, tf, hs, rfl⟩
    refine ⟨e, e', tf, hs, ?_, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
      rfl
  · rintro ⟨e, e', tf, hs, he, rfl⟩
    have hlt := (List.getElem?_eq_some_iff.mp he).choose
    have hT := Stdpp.list_insert_id he
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hlt] at hT
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hlt]
    have h := PoolStep.takePoolStep i (T.take i) e e' (T.drop (i + 1)) tf hs
      (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)])
    rwa [hT] at h

@[rocq_alias simuliris.playground.language.pool_steps_single]
theorem pool_steps_single (T : List Λ.expr) (i : Nat) (T' : List Λ.expr)
    (h : PoolStep T i T') : PoolSteps T [i] T' :=
  .poolDoSteps _ _ _ _ _ h (.poolNoSteps _)

@[rocq_alias simuliris.playground.language.pool_step_value_preservation]
theorem pool_step_value_preservation (e : Λ.expr) (T : List Λ.expr) (i j : Nat) (T' : List Λ.expr)
    (h : PoolStep T j T') (hv : Λ.val e) (hi : T[i]? = some e) : T'[i]? = some e := by
  obtain ⟨e₁, e₂, tf, hs, hj, rfl⟩ := (pool_step_iff ..).mp h
  by_cases he : i = j
  · subst j
    cases hi.symm.trans hj
    exact False.elim (Λ.val_no_step _ hv ⟨_, _, hs⟩)
  · rw [List.getElem?_append_left, List.getElem?_set_ne (Ne.symm he), hi]
    rw [List.length_set]
    exact (List.getElem?_eq_some_iff.mp hi).choose

@[rocq_alias simuliris.playground.language.pool_steps_value_preservation]
theorem pool_steps_value_preservation (e : Λ.expr) (T : List Λ.expr) (i : Nat) (J : Trace)
    (T' : List Λ.expr) (h : PoolSteps T J T') (hv : Λ.val e) (hi : T[i]? = some e) :
    T'[i]? = some e := by
  induction h with
  | poolNoSteps => exact hi
  | poolDoSteps _ _ _ _ _ hs _ ih => exact ih (pool_step_value_preservation _ _ _ _ _ hs hv hi)

@[rocq_alias simuliris.playground.language.pool_steps_trans]
theorem pool_steps_trans (T T' T'' : List Λ.expr) (I I' : Trace) (h : PoolSteps T I T')
    (h' : PoolSteps T' I' T'') : PoolSteps T (I ++ I') T'' := by
  induction h with
  | poolNoSteps => exact h'
  | poolDoSteps _ _ _ _ _ hs _ ih => exact .poolDoSteps _ _ _ _ _ hs (ih h')

@[rocq_alias simuliris.playground.language.active_threads]
def activeThreads (T : List Λ.expr) : GSet Nat :=
  ofList (((T.mapIdx Prod.mk).filter fun p => decide (¬ Λ.val p.2)).map Prod.fst)

@[rocq_alias simuliris.playground.language.active_threads_spec]
theorem activeThreads_spec (T : List Λ.expr) (i : Nat) :
    i ∈ activeThreads T ↔ ∃ e, T[i]? = some e ∧ ¬ Λ.val e := by
  rw [activeThreads, ← mem_ofList, List.mem_map]
  constructor
  · rintro ⟨⟨j, e⟩, hm, rfl⟩
    rw [List.mem_filter, List.mem_mapIdx, decide_eq_true_eq] at hm
    obtain ⟨⟨k, hk, he⟩, hv⟩ := hm
    cases he
    exact ⟨_, List.getElem?_eq_getElem hk, hv⟩
  · rintro ⟨e, hi, hv⟩
    refine ⟨(i, e), ?_, rfl⟩
    rw [List.mem_filter, List.mem_mapIdx, decide_eq_true_eq]
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨⟨i, hlt, rfl⟩, hv⟩

@[rocq_alias simuliris.playground.language.delays_for]
def DelaysFor (T : List Λ.expr) (D : Delays) :=
  ∀ i, i ∈ activeThreads T → D[i]?.isSome

@[rocq_alias simuliris.playground.language.fair_pool_step]
inductive FairPoolStep : List Λ.expr → Delays → Nat → List Λ.expr → Delays → Prop where
  | takeFairStep (i : Nat) (T T' : List Λ.expr) (D D' : Delays) :
      PoolStep T i T' →
      (∀ j n, j ≠ i → D[j]? = some n → ∃ n', n = n'.succ ∧ D'[j]? = some n') →
      FairPoolStep T D i T' D'

attribute [rocq_alias simuliris.playground.language.take_fair_step] FairPoolStep.takeFairStep

@[rocq_alias simuliris.playground.language.fair_pool_steps]
inductive FairPoolSteps : List Λ.expr → Delays → Trace → List Λ.expr → Delays → Prop where
  | fairPoolNoSteps (T : List Λ.expr) (D : Delays) : DelaysFor T D → FairPoolSteps T D [] T D
  | fairPoolDoSteps (T T' T'' : List Λ.expr) (D D' D'' : Delays) (i : Nat) (I : Trace) :
      DelaysFor T D → FairPoolStep T D i T' D' → FairPoolSteps T' D' I T'' D'' →
      FairPoolSteps T D (i :: I) T'' D''

attribute [rocq_alias simuliris.playground.language.fair_pool_no_steps] FairPoolSteps.fairPoolNoSteps
attribute [rocq_alias simuliris.playground.language.fair_pool_do_steps] FairPoolSteps.fairPoolDoSteps

@[rocq_alias simuliris.playground.language.fair_pool_step_iff]
theorem fair_pool_step_iff (T : List Λ.expr) (D : Delays) (i : Nat) (T' : List Λ.expr) (D' : Delays) :
    FairPoolStep T D i T' D' ↔ PoolStep T i T' ∧
    ∀ j n, j ≠ i → D[j]? = some n → ∃ n', n = n'.succ ∧ D'[j]? = some n' := by
  constructor
  · rintro ⟨_, _, _, _, _, h, hd⟩
    exact ⟨h, hd⟩
  · rintro ⟨h, hd⟩
    exact .takeFairStep _ _ _ _ _ h hd

@[rocq_alias simuliris.playground.language.fair_pool_step_inv]
theorem fair_pool_step_inv (T : List Λ.expr) (D : Delays) (i : Nat) (T' : List Λ.expr) (D' : Delays)
    (h : FairPoolStep T D i T' D') :
    ∃ e e' tf, Λ.step e e' tf ∧ T[i]? = some e ∧ T' = T.set i e' ++ tf ∧
      ∀ j n, j ≠ i → D[j]? = some n → ∃ n', n = n'.succ ∧ D'[j]? = some n' := by
  obtain ⟨_, _, _, _, _, hs, hd⟩ := h
  obtain ⟨e, e', tf, h, hi, he⟩ := (pool_step_iff ..).mp hs
  exact ⟨e, e', tf, h, hi, he, hd⟩

@[rocq_alias simuliris.playground.language.fair_div]
coinductive FairDiv : List Λ.expr → Delays → Prop where
  | step {T : List Λ.expr} {D : Delays} (i T' D') :
      FairPoolStep T D i T' D' → DelaysFor T D → FairDiv T' D' → FairDiv T D

attribute [rocq_alias simuliris.playground.language.fair_div_step] FairDiv.step

@[rocq_alias simuliris.playground.language.fair_div_tc]
coinductive FairDivTC : List Λ.expr → Delays → Prop where
  | step {T : List Λ.expr} {D : Delays} (I T' D') :
      I ≠ [] → FairPoolSteps T D I T' D' → FairDivTC T' D' → FairDivTC T D

attribute [rocq_alias simuliris.playground.language.fair_div_tc_step] FairDivTC.step

@[rocq_alias simuliris.playground.language.fair_div_alt]
coinductive FairDivAlt : List Λ.expr → Prop where
  | step {T : List Λ.expr} (T' I) : PoolSteps T I T' →
      (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ ofList I) →
      FairDivAlt T' → FairDivAlt T

attribute [rocq_alias simuliris.playground.language.fair_div_alt_step] FairDivAlt.step

@[rocq_alias simuliris.playground.language.active_threads_step]
theorem activeThreads_step (T : List Λ.expr) (i : Nat) (T' : List Λ.expr)
    (h : PoolStep T i T') : activeThreads T \ {i} ⊆ activeThreads T' := by
  obtain ⟨e, e', tf, hs, hi, rfl⟩ := (pool_step_iff ..).mp h
  intro j hj
  obtain ⟨ha, hn⟩ := mem_diff.mp hj
  obtain ⟨x, hx, hv⟩ := (activeThreads_spec ..).mp ha
  have hne : i ≠ j := Ne.symm (mt mem_singleton.mpr hn)
  refine (activeThreads_spec ..).mpr ⟨x, ?_, hv⟩
  rw [List.getElem?_append_left, List.getElem?_set_ne hne, hx]
  rw [List.length_set]
  exact (List.getElem?_eq_some_iff.mp hx).choose

@[rocq_alias simuliris.playground.language.threads_mono]
theorem threads_mono (T : List Λ.expr) (i : Nat) (T' : List Λ.expr) (h : PoolStep T i T') :
    threads T ⊆ threads T' := by
  obtain ⟨e, e', tf, hs, hi, rfl⟩ := (pool_step_iff ..).mp h
  exact subset_trans (threads_update T i e') (threads_weaken _ _)

@[rocq_alias simuliris.playground.language.threads_mono']
theorem threads_mono' (T : List Λ.expr) (I : Trace) (T' : List Λ.expr) (h : PoolSteps T I T') :
    threads T ⊆ threads T' := by
  induction h with
  | poolNoSteps => exact subset_refl
  | poolDoSteps _ _ _ _ _ hs _ ih => exact subset_trans (threads_mono _ _ _ hs) ih

@[rocq_alias simuliris.playground.language.fair_div_delays]
theorem fair_div_delays (T : List Λ.expr) (D : Delays) (h : FairDiv T D) : DelaysFor T D := by
  cases h
  assumption

open Iris.Std (LawfulSet FiniteSet)

/-- Induct on the outstanding set. A step outside that set decreases the
delay of a chosen thread in it, giving the inner induction. -/
@[rocq_alias simuliris.playground.language.fair_div_active_threads_steps]
theorem fair_div_active_threads_steps (T : List Λ.expr) (D : Delays) (h : FairDiv T D) :
    ∃ T' D' I, activeThreads T ⊆ LawfulSet.ofList I ∧ FairDiv T' D' ∧
      PoolSteps T I T' := by
  suffices ∀ (O : GSet Nat) T D, O ⊆ activeThreads T → FairDiv T D →
      ∃ T' D' I, O ⊆ LawfulSet.ofList I ∧ FairDiv T' D' ∧ PoolSteps T I T' from
    this _ T D LawfulSet.subset_refl h
  clear T D h
  intro O
  induction O using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction with
  | h O ihO =>
    intro T D hsub hf
    by_cases hempty : O = ∅
    · subst O
      exact ⟨T, D, [], LawfulSet.empty_subset, hf, .poolNoSteps _⟩
    obtain ⟨i, hi⟩ := FiniteSet.set_choose O (mt FiniteSet.size_empty.mp hempty)
    have hdel : DelaysFor T D := by cases hf; assumption
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hdel i (hsub i hi))
    revert T D
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro T D hsub hf _ hd
      cases hf with
      | step j T' D' hs _ hf' =>
        obtain ⟨hp, hdecr⟩ := (fair_pool_step_iff ..).mp hs
        by_cases hj : j ∈ O
        · have hlt : O \ {j} ⊂ O := by
            apply LawfulSet.ssubset_subset.mpr
            refine ⟨fun _ h => (LawfulSet.mem_diff.mp h).1, fun he => ?_⟩
            have hn : j ∈ O \ {j} := he.symm ▸ hj
            exact (LawfulSet.mem_diff.mp hn).2 (LawfulSet.mem_singleton.mpr rfl)
          have hsub' : O \ {j} ⊆ activeThreads T' := by
            intro k hk
            obtain ⟨h₁, h₂⟩ := LawfulSet.mem_diff.mp hk
            exact activeThreads_step _ _ _ hp k (LawfulSet.mem_diff.mpr ⟨hsub k h₁, h₂⟩)
          obtain ⟨T'', D'', I, hI, hf'', ht⟩ := ihO _ hlt T' D' hsub' hf'
          refine ⟨T'', D'', j :: I, ?_, hf'', .poolDoSteps _ _ _ _ _ hp ht⟩
          intro k hk
          apply LawfulSet.mem_ofList.mp
          by_cases he : k = j
          · exact List.mem_cons.mpr (.inl he)
          · exact List.mem_cons.mpr (.inr (LawfulSet.mem_ofList.mpr
              (hI k (LawfulSet.mem_diff.mpr ⟨hk, mt LawfulSet.mem_singleton.mp he⟩))))
        · have hij : i ≠ j := fun he => hj (he ▸ hi)
          obtain ⟨d', rfl, hd'⟩ := hdecr i d hij hd
          have hsub' : O ⊆ activeThreads T' := by
            intro k hk
            apply activeThreads_step _ _ _ hp k
            exact LawfulSet.mem_diff.mpr ⟨hsub k hk, fun he => hj (LawfulSet.mem_singleton.mp he ▸ hk)⟩
          obtain ⟨T'', D'', I, hI, hf'', ht⟩ := ihd d' (Nat.lt_succ_self _) T' D'
            hsub' hf' (fair_div_delays _ _ hf') hd'
          refine ⟨T'', D'', j :: I, ?_, hf'', .poolDoSteps _ _ _ _ _ hp ht⟩
          exact fun k hk => LawfulSet.mem_ofList.mp
            (List.mem_cons.mpr (.inr (LawfulSet.mem_ofList.mpr (hI k hk))))

@[rocq_alias simuliris.playground.language.fair_div_has_active]
theorem fair_div_has_active (T : List Λ.expr) (D : Delays) (h : FairDiv T D) :
    ∅ ⊂ activeThreads T := by
  cases h with
  | step j _ _ hs _ _ =>
    obtain ⟨e, _, _, hp, hlook, _, _⟩ := fair_pool_step_inv _ _ _ _ _ hs
    have hj := (activeThreads_spec T j).mpr
      ⟨e, hlook, fun hv => Λ.val_no_step e hv ⟨_, _, hp⟩⟩
    refine ssubset_subset.mpr ⟨empty_subset, fun he => ?_⟩
    rw [← he] at hj
    exact mem_empty hj

@[rocq_alias simuliris.playground.language.fair_div_fair_div_alt]
theorem fair_div_fair_div_alt (T : List Λ.expr) (D : Delays) (h : FairDiv T D) :
    FairDivAlt T := by
  refine FairDivAlt.coinduct (fun U => ∃ E, FairDiv U E) ?_ T ⟨D, h⟩
  rintro U ⟨E, hf⟩
  have hact := fair_div_has_active U E hf
  obtain ⟨U', E', I, hsub, hf', hs⟩ := fair_div_active_threads_steps U E hf
  exact ⟨U', I, hs, ⟨hact, hsub⟩, E', hf'⟩

@[rocq_alias simuliris.playground.language.pool_step_to_fair_pool_step]
theorem pool_step_to_fair_pool_step (T : List Λ.expr) (i : Nat) (T' : List Λ.expr) (D : Delays)
    (h : PoolStep T i T') :
    FairPoolStep T ((D.map fun _ => Nat.succ).insert i 0) i T' D := by
  apply (fair_pool_step_iff ..).mpr
  refine ⟨h, ?_⟩
  intro j n hne hlook
  rw [GMap.lookup_insert_ne hne, Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff] at hlook
  obtain ⟨d, hd, rfl⟩ := hlook
  exact ⟨d, rfl, hd⟩

@[rocq_alias simuliris.playground.language.delays_for_trace]
def delaysForTrace : List Nat → Delays → Delays
  | [], D => D
  | i :: I, D => ((delaysForTrace I D).map fun _ => Nat.succ).insert i 0

@[rocq_alias simuliris.playground.language.active_only]
def activeOnly (T : List Λ.expr) (D : Delays) : Delays :=
  GMap.filter (fun i _ => decide (i ∈ activeThreads T)) D

@[rocq_alias simuliris.playground.language.trace_delays]
abbrev traceDelays (T : List Λ.expr) (I : List Nat) (D : Delays) := activeOnly T (delaysForTrace I D)

omit Λ in
@[rocq_alias simuliris.playground.language.delays_for_trace_oblivious_single]
theorem delays_for_trace_oblivious_single (i : Nat) (I : List Nat) (D₁ D₂ : Delays) (h : i ∈ I) :
    (delaysForTrace I D₁)[i]? = (delaysForTrace I D₂)[i]? := by
  induction h with
  | head => simp [delaysForTrace]
  | tail j _ ih =>
    by_cases he : i = j
    · subst j
      simp [delaysForTrace]
    · rw [delaysForTrace, delaysForTrace, GMap.lookup_insert_ne he, GMap.lookup_insert_ne he,
        Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_map, ih]

@[rocq_alias simuliris.playground.language.delays_for_trace_oblivious]
theorem delays_for_trace_oblivious (T : List Λ.expr) (I : List Nat) (D₁ D₂ : Delays)
    (h : activeThreads T ⊆ LawfulSet.ofList I) :
    traceDelays T I D₁ = traceDelays T I D₂ := by
  apply GMap.ext
  intro i
  unfold traceDelays activeOnly
  rw [GMap.lookup_filter, GMap.lookup_filter]
  by_cases hi : i ∈ activeThreads T
  · rw [delays_for_trace_oblivious_single i I D₁ D₂ (LawfulSet.mem_ofList.mpr (h i hi))]
  · simp [hi]

@[rocq_alias simuliris.playground.language.delays_for_active_only]
theorem delays_for_active_only (T : List Λ.expr) (D : Delays) :
    DelaysFor T (activeOnly T D) ↔ DelaysFor T D := by
  constructor
  · intro hd j hj
    obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp (hd j hj)
    exact Option.isSome_iff_exists.mpr ⟨d, (GMap.lookup_filter_some.mp h).1⟩
  · intro hd j hj
    obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp (hd j hj)
    exact Option.isSome_iff_exists.mpr ⟨d, GMap.lookup_filter_some.mpr ⟨h, decide_eq_true hj⟩⟩

@[rocq_alias simuliris.playground.language.pool_step_delays_for]
theorem pool_step_delays_for (T : List Λ.expr) (i : Nat) (T' : List Λ.expr) (D : Delays)
    (hs : PoolStep T i T') (hd : DelaysFor T' D) :
    DelaysFor T ((D.map fun _ => Nat.succ).insert i 0) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp
  rw [GMap.lookup_insert_ne he, Std.ExtTreeMap.getElem?_map, Option.isSome_map]
  exact hd j (activeThreads_step _ _ _ hs j
    (LawfulSet.mem_diff.mpr ⟨hj, mt LawfulSet.mem_singleton.mp he⟩))

@[rocq_alias simuliris.playground.language.pool_steps_delays_for]
theorem pool_steps_delays_for (T : List Λ.expr) (I : Trace) (T' : List Λ.expr) (D : Delays)
    (hs : PoolSteps T I T') (hd : DelaysFor T' D) : DelaysFor T (delaysForTrace I D) := by
  induction hs with
  | poolNoSteps => exact hd
  | poolDoSteps _ _ _ _ _ h _ ih => exact pool_step_delays_for _ _ _ _ h (ih hd)

@[rocq_alias simuliris.playground.language.pool_steps_to_fair_pool_steps]
theorem pool_steps_to_fair_pool_steps (T : List Λ.expr) (I : Trace) (T' : List Λ.expr) (D : Delays)
    (hs : PoolSteps T I T') (hd : DelaysFor T' D) :
    FairPoolSteps T (delaysForTrace I D) I T' D := by
  induction hs with
  | poolNoSteps => exact .fairPoolNoSteps _ _ hd
  | poolDoSteps _ _ _ _ _ h ht ih =>
    have hd' := pool_steps_delays_for _ _ _ _ ht hd
    exact .fairPoolDoSteps _ _ _ _ _ _ _ _ (pool_step_delays_for _ _ _ _ h hd')
      (pool_step_to_fair_pool_step _ _ _ _ h) (ih hd)

@[rocq_alias simuliris.playground.language.fair_pool_active_only]
theorem fair_pool_active_only (T : List Λ.expr) (D : Delays) (i : Nat) (T' : List Λ.expr) (D' : Delays)
    (h : FairPoolStep T D i T' D') :
    FairPoolStep T (activeOnly T D) i T' (activeOnly T' D') := by
  cases h with
  | takeFairStep _ _ _ _ _ hs hdecr =>
    refine .takeFairStep _ _ _ _ _ hs ?_
    intro j d hne hact
    obtain ⟨hd, ha⟩ := GMap.lookup_filter_some.mp hact
    obtain ⟨d', rfl, hd'⟩ := hdecr j d hne hd
    refine ⟨d', rfl, GMap.lookup_filter_some.mpr ⟨hd', decide_eq_true ?_⟩⟩
    exact activeThreads_step _ _ _ hs j
      (LawfulSet.mem_diff.mpr ⟨of_decide_eq_true ha, mt LawfulSet.mem_singleton.mp hne⟩)

@[rocq_alias simuliris.playground.language.fair_pool_steps_active_only]
theorem fair_pool_steps_active_only (T : List Λ.expr) (D : Delays) (I : Trace) (T' : List Λ.expr) (D' : Delays)
    (h : FairPoolSteps T D I T' D') :
    FairPoolSteps T (activeOnly T D) I T' (activeOnly T' D') := by
  induction h with
  | fairPoolNoSteps _ _ hd => exact .fairPoolNoSteps _ _ ((delays_for_active_only _ _).mpr hd)
  | fairPoolDoSteps _ _ _ _ _ _ _ _ hd hs _ ih =>
    exact .fairPoolDoSteps _ _ _ _ _ _ _ _ ((delays_for_active_only _ _).mpr hd)
      (fair_pool_active_only _ _ _ _ _ hs) ih

@[rocq_alias simuliris.playground.language.fair_div_alt_trace]
theorem fair_div_alt_trace (T : List Λ.expr) (h : FairDivAlt T) :
    ∃ I T', (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) ∧
      PoolSteps T I T' ∧ FairDivAlt T' := by
  cases h with
  | step T' I hs hsub hf => exact ⟨I, T', hsub, hs, hf⟩

@[rocq_alias simuliris.playground.language.fair_div_alt_trace_strong]
noncomputable opaque fairDivAltTraceStrong (T : List Λ.expr) (div : FairDivAlt T) :
    { I : List Nat // ∃ T', (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) ∧
      PoolSteps T I T' ∧ FairDivAlt T' } :=
  Classical.indefiniteDescription _ (fair_div_alt_trace T div)

@[rocq_alias simuliris.playground.language.fair_div_alt_delays]
noncomputable def fairDivAltDelays (T : List Λ.expr) (div : FairDivAlt T) : Delays :=
  activeOnly T (delaysForTrace (fairDivAltTraceStrong T div).val ∅)

@[rocq_alias simuliris.playground.language.delays_for_delays_for_trace]
theorem delays_for_delays_for_trace (T T' : List Λ.expr) (I : Trace) (D : Delays)
    (hsub : activeThreads T ⊆ LawfulSet.ofList I) (hs : PoolSteps T I T') :
    DelaysFor T (delaysForTrace I D) := by
  apply (delays_for_active_only _ _).mp
  change DelaysFor T (traceDelays T I D)
  rw [delays_for_trace_oblivious T I D (GMap.ofSet 0 (threads T')) hsub]
  apply (delays_for_active_only _ _).mpr
  apply pool_steps_delays_for _ _ _ _ hs
  intro j hj
  obtain ⟨e, hlook, _⟩ := (activeThreads_spec T' j).mp hj
  exact Option.isSome_iff_exists.mpr ⟨0, GMap.lookup_ofSet_of_mem
    ((threads_spec T' j).mpr ⟨e, hlook⟩)⟩

@[rocq_alias simuliris.playground.language.fair_pool_steps_delays_for_start]
theorem fair_pool_steps_delays_for_start (T : List Λ.expr) (D : Delays) (I : Trace)
    (T' : List Λ.expr) (D' : Delays) (h : FairPoolSteps T D I T' D') : DelaysFor T D := by
  cases h <;> assumption

@[rocq_alias simuliris.playground.language.fair_pool_steps_delays_for_end]
theorem fair_pool_steps_delays_for_end (T : List Λ.expr) (D : Delays) (I : Trace)
    (T' : List Λ.expr) (D' : Delays) (h : FairPoolSteps T D I T' D') : DelaysFor T' D' := by
  induction h <;> assumption

@[rocq_alias simuliris.playground.language.fair_div_alt_inv]
theorem fair_div_alt_inv (T : List Λ.expr) (div : FairDivAlt T) :
    ∃ T', ∃ div' : FairDivAlt T', ∃ I, I ≠ [] ∧
      FairPoolSteps T (fairDivAltDelays T div) I T' (fairDivAltDelays T' div') := by
  unfold fairDivAltDelays
  generalize htr : fairDivAltTraceStrong T div = tr
  obtain ⟨I, T', ⟨hne, hsub⟩, hs, div'⟩ := tr
  refine ⟨T', div', I, ?_, ?_⟩
  · rintro rfl
    have hempty : activeThreads T = ∅ := by
      apply LawfulSet.ext
      intro i
      exact ⟨fun hi => by have := hsub i hi; simp at this, fun hi => (LawfulSet.mem_empty hi).elim⟩
    exact (LawfulSet.ssubset_subset.mp hne).2 hempty.symm
  · let D' := delaysForTrace (fairDivAltTraceStrong T' div').val ∅
    change FairPoolSteps T (traceDelays T I ∅) I T' (activeOnly T' D')
    rw [delays_for_trace_oblivious T I ∅ D' hsub]
    apply fair_pool_steps_active_only
    apply pool_steps_to_fair_pool_steps _ _ _ _ hs
    obtain ⟨T'', hsub', hs', _⟩ := (fairDivAltTraceStrong T' div').property
    exact delays_for_delays_for_trace T' T'' _ ∅ hsub'.2 hs'

@[rocq_alias simuliris.playground.language.fair_div_insert_steps]
theorem fair_div_insert_steps (T : List Λ.expr) (D : Delays) (I : Trace) (T' : List Λ.expr)
    (D' : Delays) (h : FairPoolSteps T D I T' D') (hf : FairDiv T' D') : FairDiv T D := by
  induction h with
  | fairPoolNoSteps => exact hf
  | fairPoolDoSteps _ _ _ _ _ _ i _ hd hs _ ih => exact .step i _ _ hs hd (ih hf)

@[rocq_alias simuliris.playground.language.fair_pool_steps_concat]
theorem fair_pool_steps_concat (T : List Λ.expr) (D : Delays) (I : Trace)
    (T' : List Λ.expr) (D' : Delays) (J : Trace) (T''' : List Λ.expr) (D''' : Delays)
    (h : FairPoolSteps T D I T' D') (h' : FairPoolSteps T' D' J T''' D''') :
    FairPoolSteps T D (I ++ J) T''' D''' := by
  induction h with
  | fairPoolNoSteps => exact h'
  | fairPoolDoSteps _ _ _ _ _ _ _ _ hd hs _ ih =>
    exact .fairPoolDoSteps _ _ _ _ _ _ _ _ hd hs (ih h')

@[rocq_alias simuliris.playground.language.fair_div_tc_insert_steps]
theorem fair_div_tc_insert_steps (T : List Λ.expr) (D : Delays) (I : Trace)
    (T' : List Λ.expr) (D' : Delays) (hs : FairPoolSteps T D I T' D') (h : FairDivTC T' D') :
    FairDivTC T D := by
  cases h with
  | step J U E hne hs' hd =>
    refine .step (I ++ J) U E ?_ (fair_pool_steps_concat _ _ _ _ _ _ _ _ hs hs') hd
    cases I <;> simp [hne]

@[rocq_alias simuliris.playground.language.fair_div_alt_fair_div_tc]
theorem fair_div_alt_fair_div_tc (T : List Λ.expr) (div : FairDivAlt T) :
    ∃ D, FairDivTC T D := by
  refine ⟨fairDivAltDelays T div, FairDivTC.coinduct
    (fun U E => ∃ h : FairDivAlt U, E = fairDivAltDelays U h) ?_ _ _ ⟨div, rfl⟩⟩
  rintro U E ⟨h, rfl⟩
  obtain ⟨U', h', I, hne, hs⟩ := fair_div_alt_inv U h
  cases I with
  | nil => exact (hne rfl).elim
  | cons i I =>
    cases hs with
    | fairPoolDoSteps _ _ _ _ _ _ _ _ hd hp ht =>
      exact ⟨i :: I, U', _, hne, .fairPoolDoSteps _ _ _ _ _ _ _ _ hd hp ht, h', rfl⟩

@[rocq_alias simuliris.playground.language.fair_div_tc_fair_div]
theorem fair_div_tc_fair_div (T : List Λ.expr) (D : Delays) (h : FairDivTC T D) : FairDiv T D := by
  refine FairDiv.coinduct FairDivTC ?_ T D h
  intro U E htc
  cases htc with
  | step I U' E' hne hs hd =>
    cases hs with
    | fairPoolNoSteps => exact (hne rfl).elim
    | fairPoolDoSteps _ _ _ _ _ _ i _ hdel hstep htail =>
      exact ⟨i, _, _, hstep, hdel, fair_div_tc_insert_steps _ _ _ _ _ htail hd⟩

@[rocq_alias simuliris.playground.language.fair_div_iff]
theorem fair_div_iff (T : List Λ.expr) : FairDivAlt T ↔ ∃ D, FairDiv T D := by
  constructor
  · intro h
    obtain ⟨D, hd⟩ := fair_div_alt_fair_div_tc T h
    exact ⟨D, fair_div_tc_fair_div T D hd⟩
  · rintro ⟨D, hd⟩
    exact fair_div_fair_div_alt T D hd

end LanguageSetup
end Simuliris.Playground
