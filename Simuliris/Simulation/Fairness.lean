/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/fairness.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Language

@[expose] public section

namespace Simuliris
open Iris.Std (LawfulSet FiniteSet)

variable {Λ : Language}

@[rocq_alias simuliris.simulation.fairness.enabled]
def Enabled (p : Prog Λ) (i : Nat) (T : TPool Λ) (σ : Λ.state) : Prop :=
  ∃ e, T[i]? = some e ∧ Reducible p e σ

/-- The paired projections correspond to the source's pool, state and id notation. -/
abbrev ExecEntry (Λ : Language) := (TPool Λ × Λ.state) × Nat

@[rocq_alias simuliris.simulation.fairness.exec]
abbrev Exec (Λ : Language) := Nat → ExecEntry Λ

abbrev ExecEntry.pool (a : ExecEntry Λ) := a.1.1
abbrev ExecEntry.state (a : ExecEntry Λ) := a.1.2
abbrev ExecEntry.id (a : ExecEntry Λ) := a.2

@[rocq_alias simuliris.simulation.fairness.diverges]
def Diverges (p : Prog Λ) (f : Exec Λ) (T : TPool Λ) (σ : Λ.state) : Prop :=
  (f 0).pool = T ∧ (f 0).state = σ ∧
  ∀ n, PoolStep p (f n).pool (f n).state (f n).id (f (n+1)).pool (f (n+1)).state

@[rocq_alias simuliris.simulation.fairness.div_exec]
structure DivExec (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) where
  theExec : Exec Λ
  exec_diverges : Diverges p theExec T σ

attribute [rocq_alias simuliris.simulation.fairness.Build_div_exec] DivExec.mk
attribute [rocq_alias simuliris.simulation.fairness.the_exec] DivExec.theExec
attribute [rocq_alias simuliris.simulation.fairness.exec_diverges] DivExec.exec_diverges

variable {p : Prog Λ} {T : TPool Λ} {D : GMap Nat Nat} {σ : Λ.state}

instance : CoeFun (DivExec p T σ) (fun _ => Exec Λ) := ⟨DivExec.theExec⟩

@[rocq_alias simuliris.simulation.fairness.eventually_always_enabled]
def EventuallyAlwaysEnabled (i : Nat) (f : DivExec p T σ) : Prop :=
  ∃ m, ∀ n, m ≤ n → Enabled p i (f n).pool (f n).state

@[rocq_alias simuliris.simulation.fairness.always_eventually_steps]
def AlwaysEventuallySteps (i : Nat) (f : DivExec p T σ) : Prop :=
  ∀ m, ∃ n, m ≤ n ∧ (f n).id = i

@[rocq_alias simuliris.simulation.fairness.fair]
def Fair (f : DivExec p T σ) : Prop :=
  ∀ i, EventuallyAlwaysEnabled i f → AlwaysEventuallySteps i f

@[rocq_alias simuliris.simulation.fairness.fair_div]
def FairDiv (p : Prog Λ) (T : TPool Λ) (σ : Λ.state) : Prop := ∃ f : DivExec p T σ, Fair f

/-! ### Diverging executions -/

@[rocq_alias simuliris.simulation.fairness.div_exec_advance]
def divExecAdvance (f : DivExec p T σ) (n : Nat) : DivExec p (f n).pool (f n).state where
  theExec m := f (n + m)
  exec_diverges := by
    refine ⟨rfl, rfl, fun k => ?_⟩
    exact f.exec_diverges.2.2 (n + k)

@[rocq_alias simuliris.simulation.fairness.div_exec_extend]
def divExecExtend {i : Nat} {T' : TPool Λ} {σ' : Λ.state} (f : DivExec p T' σ')
    (hs : PoolStep p T σ i T' σ') : DivExec p T σ where
  theExec
    | 0 => ((T, σ), i)
    | n+1 => f n
  exec_diverges := by
    refine ⟨rfl, rfl, fun n => ?_⟩
    cases n with
    | zero =>
      change PoolStep p T σ i (f 0).pool (f 0).state
      rwa [f.exec_diverges.1, f.exec_diverges.2.1]
    | succ n => exact f.exec_diverges.2.2 n

@[rocq_alias simuliris.simulation.fairness.div_exec_next]
def divExecNext (f : DivExec p T σ) : DivExec p (f 1).pool (f 1).state := divExecAdvance f 1

@[rocq_alias simuliris.simulation.fairness.div_exec_trace]
def divExecTrace (f : DivExec p T σ) (n : Nat) : List Nat :=
  (List.range n).map fun i => (f i).id

@[rocq_alias simuliris.simulation.fairness.div_exec_trace_spec]
theorem divExecTrace_spec (f : DivExec p T σ) (n i : Nat) :
    i ∈ divExecTrace f n ↔ ∃ m, (f m).id = i ∧ m < n := by
  simp only [divExecTrace, List.mem_map, List.mem_range, and_comm]

@[rocq_alias simuliris.simulation.fairness.div_exec_trace_zero]
theorem divExecTrace_zero (f : DivExec p T σ) : divExecTrace f 0 = [] := rfl

@[rocq_alias simuliris.simulation.fairness.div_exec_trace_succ]
theorem divExecTrace_succ (f : DivExec p T σ) (n : Nat) :
    divExecTrace f (n+1) = (f 0).id :: divExecTrace (divExecNext f) n := by
  simp only [divExecTrace, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact congrArg (fun g => (List.range n).map g) (funext fun i => by
    simp [divExecNext, divExecAdvance, Nat.add_comm])

@[rocq_alias simuliris.simulation.fairness.div_exec_next_step]
theorem divExecNext_step (p : Prog Λ) (T σ) (f : DivExec p T σ) :
    PoolStep p T σ (f 0).id (divExecNext f 0).pool (divExecNext f 0).state := by
  rw [(divExecNext f).exec_diverges.1, (divExecNext f).exec_diverges.2.1]
  have h := f.exec_diverges.2.2 0
  rw [f.exec_diverges.1, f.exec_diverges.2.1] at h
  exact h

@[rocq_alias simuliris.simulation.fairness.div_exec_steps]
theorem divExec_steps (f : DivExec p T σ) (n : Nat) :
    PoolSteps p T σ (divExecTrace f n) (f n).pool (f n).state := by
  induction n generalizing T σ with
  | zero =>
    rw [f.exec_diverges.1, f.exec_diverges.2.1]
    exact .refl _ _
  | succ n ih =>
    rw [divExecTrace_succ]
    refine .step _ _ _ _ _ _ _ _ (divExecNext_step p T σ f) ?_
    have ht := ih (divExecNext f)
    change PoolSteps p (f 1).pool (f 1).state _ (f (1+n)).pool (f (1+n)).state at ht
    rw [Nat.add_comm 1] at ht
    exact ht

/-! ### Active threads

Under pool safety a thread is enabled precisely when it is not a value.
-/

@[rocq_alias simuliris.simulation.fairness.active_threads]
def activeThreads (T : TPool Λ) : GSet Nat :=
  LawfulSet.ofList (((T.mapIdx Prod.mk).filter fun a => (toVal a.2).isNone).map Prod.fst)

@[rocq_alias simuliris.simulation.fairness.active_threads_spec]
theorem activeThreads_spec (T : TPool Λ) (i : Nat) :
    i ∈ activeThreads T ↔ ∃ e, T[i]? = some e ∧ toVal e = none := by
  rw [activeThreads, ← LawfulSet.mem_ofList, List.mem_map]
  constructor
  · rintro ⟨⟨j, e⟩, hj, rfl⟩
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hj
    obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨_, List.getElem?_eq_getElem hi, Option.isNone_iff_eq_none.mp hn⟩
  · rintro ⟨e, h, hn⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨(i, T[i]), List.mem_filter.mpr ⟨List.mem_mapIdx.mpr ⟨i, hi, rfl⟩,
      Option.isNone_iff_eq_none.mpr hn⟩, rfl⟩

@[rocq_alias simuliris.simulation.fairness.active_threads_step]
theorem activeThreads_step (p : Prog Λ) (T σ i T' σ') (hs : PoolStep p T σ i T' σ') :
    activeThreads T \ {i} ⊆ activeThreads T' := by
  obtain ⟨_, e', efs, _, _, rfl⟩ := (pool_step_iff p _ _ _ _ _).mp hs
  intro j hj
  rw [LawfulSet.mem_diff, LawfulSet.mem_singleton] at hj
  obtain ⟨e'', hlook, hn⟩ := (activeThreads_spec T j).mp hj.1
  have hlt := (List.getElem?_eq_some_iff.mp hlook).choose
  apply (activeThreads_spec _ j).mpr
  exact ⟨e'', by rw [List.getElem?_append_left (by simpa using hlt),
    List.getElem?_set_ne (Ne.symm hj.2), hlook], hn⟩

@[rocq_alias simuliris.simulation.fairness.active_threads_steps]
theorem activeThreads_steps (p : Prog Λ) (T σ I T' σ') (hs : PoolSteps p T σ I T' σ') :
    activeThreads T \ LawfulSet.ofList I ⊆ activeThreads T' := by
  induction hs with
  | refl =>
    intro j hj
    exact (LawfulSet.mem_diff.mp hj).1
  | step _ _ _ _ _ _ i I h _ ih =>
    intro j hj
    rw [LawfulSet.mem_diff, ← LawfulSet.mem_ofList, List.mem_cons, not_or] at hj
    have hact := activeThreads_step p _ _ _ _ _ h j
      (LawfulSet.mem_diff.mpr ⟨hj.1, mt LawfulSet.mem_singleton.mp hj.2.1⟩)
    exact ih j (LawfulSet.mem_diff.mpr ⟨hact, mt LawfulSet.mem_ofList.mpr hj.2.2⟩)

@[rocq_alias simuliris.simulation.fairness.active_safe_enabled]
theorem active_safe_enabled (i : Nat) (p : Prog Λ) (T σ)
    (hsafe : PoolSafe p T σ) (hact : i ∈ activeThreads T) : Enabled p i T σ := by
  obtain ⟨e, hlook, hn⟩ := (activeThreads_spec T i).mp hact
  refine ⟨e, hlook, ?_⟩
  have h := pool_safe_threads_safe p T σ i e hsafe hlook
  rcases h [e] σ [] (.refl _ _) e 0 rfl with hv | hr
  · simp [hn] at hv
  · exact hr

@[rocq_alias simuliris.simulation.fairness.active_eventually_steps]
theorem active_eventually_steps (p : Prog Λ) (T σ) (f : DivExec p T σ) (i : Nat)
    (hf : Fair f) (hsafe : PoolSafe p T σ) (hact : i ∈ activeThreads T) :
    ∃ n, (f n).id = i := by
  apply Classical.byContradiction
  intro hne
  have he : EventuallyAlwaysEnabled i f := by
    refine ⟨0, fun n _ => ?_⟩
    have h := divExec_steps f n
    apply active_safe_enabled i p _ _ (pool_steps_safe p _ _ _ _ _ h hsafe)
    apply activeThreads_steps p _ _ _ _ _ h i
    refine LawfulSet.mem_diff.mpr ⟨hact, fun hm => ?_⟩
    obtain ⟨m, heq, _⟩ := (divExecTrace_spec f n i).mp (LawfulSet.mem_ofList.mpr hm)
    exact hne ⟨m, heq⟩
  obtain ⟨n, _, h⟩ := hf i he 0
  exact hne ⟨n, h⟩

section CoinductiveInductiveFairness

/-- Each finite round services all initially active threads, with at least
one such thread. The next round begins in the resulting configuration. -/
@[rocq_alias simuliris.simulation.fairness.fair_div_coind]
coinductive FairDivCoind (p : Prog Λ) : TPool Λ → Λ.state → Prop where
  | step {T : TPool Λ} {σ : Λ.state} (T' σ' I) :
    PoolSteps p T σ I T' σ' →
    (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) →
    FairDivCoind p T' σ' → FairDivCoind p T σ

attribute [rocq_alias simuliris.simulation.fairness.fair_div_coind_step] FairDivCoind.step

@[rocq_alias simuliris.simulation.fairness.all_active_eventually_step]
theorem all_active_eventually_step (p : Prog Λ) (T σ) (f : DivExec p T σ)
    (hf : Fair f) (hsafe : PoolSafe p T σ) :
    ∃ n, activeThreads T ⊆ LawfulSet.ofList (divExecTrace f n) := by
  suffices ∀ O : GSet Nat, O ⊆ activeThreads T →
      ∃ n, O ⊆ LawfulSet.ofList (divExecTrace f n) from
    this _ LawfulSet.subset_refl
  intro O
  induction O using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction with
  | h O ih =>
    intro hsub
    by_cases hempty : O = ∅
    · subst O
      exact ⟨0, LawfulSet.empty_subset⟩
    obtain ⟨j, hj⟩ := FiniteSet.set_choose O (mt FiniteSet.size_empty.mp hempty)
    obtain ⟨n₁, hn₁⟩ := active_eventually_steps p T σ f j hf hsafe (hsub j hj)
    have hlt : O \ {j} ⊂ O := by
      apply LawfulSet.ssubset_subset.mpr
      refine ⟨fun _ h => (LawfulSet.mem_diff.mp h).1, fun he => ?_⟩
      have hn : j ∈ O \ {j} := he.symm ▸ hj
      exact (LawfulSet.mem_diff.mp hn).2 (LawfulSet.mem_singleton.mpr rfl)
    obtain ⟨n₂, hn₂⟩ := ih _ hlt (fun k hk => hsub k (LawfulSet.mem_diff.mp hk).1)
    refine ⟨max n₁ n₂ + 1, fun k hk => LawfulSet.mem_ofList.mp ?_⟩
    apply (divExecTrace_spec _ _ _).mpr
    by_cases heq : j = k
    · exact ⟨n₁, hn₁.trans heq, by omega⟩
    · have hm := hn₂ k (LawfulSet.mem_diff.mpr ⟨hk, mt LawfulSet.mem_singleton.mp (Ne.symm heq)⟩)
      obtain ⟨m, h, hlt⟩ := (divExecTrace_spec f n₂ k).mp (LawfulSet.mem_ofList.mpr hm)
      exact ⟨m, h, by omega⟩

@[rocq_alias simuliris.simulation.fairness.div_exec_some_active]
theorem divExec_some_active (p : Prog Λ) (T σ) (f : DivExec p T σ) :
    ∃ i, i ∈ activeThreads T := by
  refine ⟨(f 0).id, (activeThreads_spec _ _).mpr ?_⟩
  obtain ⟨e, _, _, hs, hlook, _⟩ := (pool_step_iff p _ _ _ _ _).mp (divExecNext_step p T σ f)
  exact ⟨e, hlook, val_stuck p _ _ _ _ _ hs⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_exec_advance]
theorem fair_divExecAdvance (p : Prog Λ) (T σ) (f : DivExec p T σ) (n : Nat)
    (hf : Fair f) : Fair (divExecAdvance f n) := by
  intro i hen
  have he : EventuallyAlwaysEnabled i f := by
    obtain ⟨m, hm⟩ := hen
    refine ⟨m + n, fun n' hn' => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn'
    rw [show m + n + d = n + (m + d) by omega]
    exact hm (m + d) (by omega)
  intro k
  obtain ⟨m', hm', hs⟩ := hf i he (n + k)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
  refine ⟨k + d, by omega, ?_⟩
  change (f (n + (k + d))).id = i
  rwa [← Nat.add_assoc]

@[rocq_alias simuliris.simulation.fairness.fair_div_post_fix_coind]
theorem fair_div_post_fix_coind (p : Prog Λ) (T σ) (h : FairDiv p T σ) (hsafe : PoolSafe p T σ) :
    ∃ I T' σ', FairDiv p T' σ' ∧ PoolSafe p T' σ' ∧ PoolSteps p T σ I T' σ' ∧
      (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨n, hsub⟩ := all_active_eventually_step p T σ f hf hsafe
  obtain ⟨i, hact⟩ := divExec_some_active p T σ f
  refine ⟨divExecTrace f n, (f n).pool, (f n).state, ⟨divExecAdvance f n,
    fair_divExecAdvance p T σ f n hf⟩, pool_steps_safe p _ _ _ _ _ (divExec_steps f n) hsafe,
    divExec_steps f n, LawfulSet.ssubset_subset.mpr ⟨LawfulSet.empty_subset, ?_⟩, hsub⟩
  intro he
  rw [← he] at hact
  exact LawfulSet.mem_empty hact

@[rocq_alias simuliris.simulation.fairness.fair_div_to_fair_div_coind]
theorem fair_div_to_fair_div_coind (p : Prog Λ) (T σ) (hf : FairDiv p T σ)
    (hsafe : PoolSafe p T σ) : FairDivCoind p T σ := by
  refine FairDivCoind.coinduct p (fun T σ => FairDiv p T σ ∧ PoolSafe p T σ)
    ?_ T σ ⟨hf, hsafe⟩
  rintro U τ ⟨hf', hsafe'⟩
  obtain ⟨I, U', τ', hf'', hsafe'', hs, hact⟩ := fair_div_post_fix_coind p U τ hf' hsafe'
  exact ⟨U', τ', I, hs, hact, hf'', hsafe''⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_step]
theorem fair_div_step (p : Prog Λ) (T σ i T' σ') (h : FairDiv p T' σ')
    (hs : PoolStep p T σ i T' σ') : FairDiv p T σ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨divExecExtend f hs, ?_⟩
  intro j hen m
  have he : EventuallyAlwaysEnabled j f := by
    obtain ⟨n, hn⟩ := hen
    exact ⟨n - 1, fun k hk => hn (k+1) (by omega)⟩
  obtain ⟨m', hm', hstep⟩ := hf j he m
  exact ⟨m'+1, by omega, hstep⟩

end CoinductiveInductiveFairness

section DelayBasedFairness

abbrev Delays := GMap Nat Nat

@[rocq_alias simuliris.simulation.fairness.delays_for]
def DelaysFor (T : TPool Λ) (D : Delays) : Prop :=
  ∀ i : Nat, i ∈ activeThreads T → D[i]?.isSome

@[rocq_alias simuliris.simulation.fairness.step_decr]
def StepDecr (i : Nat) (D D' : Delays) : Prop :=
  ∀ (j : Nat) n, j ≠ i → D[j]? = some n → ∃ n', n = n' + 1 ∧ D'[j]? = some n'

@[rocq_alias simuliris.simulation.fairness.fair_pool_step]
inductive FairPoolStep (p : Prog Λ) :
    TPool Λ → Delays → Λ.state → Nat → TPool Λ → Delays → Λ.state → Prop where
  | take (i T T' σ σ' D D') : PoolStep p T σ i T' σ' → StepDecr i D D' →
    FairPoolStep p T D σ i T' D' σ'

attribute [rocq_alias simuliris.simulation.fairness.take_fair_step] FairPoolStep.take

@[rocq_alias simuliris.simulation.fairness.fair_pool_steps]
inductive FairPoolSteps (p : Prog Λ) :
    TPool Λ → Delays → Λ.state → List Nat → TPool Λ → Delays → Λ.state → Prop where
  | noSteps (T : TPool Λ) (σ : Λ.state) (D : Delays) : DelaysFor T D → FairPoolSteps p T D σ [] T D σ
  | doSteps (T T' T'' D D' D'' σ σ' σ'' i I) :
    DelaysFor T D → FairPoolStep p T D σ i T' D' σ' → FairPoolSteps p T' D' σ' I T'' D'' σ'' →
    FairPoolSteps p T D σ (i :: I) T'' D'' σ''

attribute [rocq_alias simuliris.simulation.fairness.fair_pool_no_steps] FairPoolSteps.noSteps
attribute [rocq_alias simuliris.simulation.fairness.fair_pool_do_steps] FairPoolSteps.doSteps

@[rocq_alias simuliris.simulation.fairness.fair_div_delay]
coinductive FairDivDelay (p : Prog Λ) : TPool Λ → Delays → Λ.state → Prop where
  | step {T : TPool Λ} {D : Delays} {σ : Λ.state} (i T' D' σ') :
    FairPoolStep p T D σ i T' D' σ' → DelaysFor T D →
    FairDivDelay p T' D' σ' → FairDivDelay p T D σ

attribute [rocq_alias simuliris.simulation.fairness.fair_div_delay_step] FairDivDelay.step

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_tc]
coinductive FairDivDelayTC (p : Prog Λ) : TPool Λ → Delays → Λ.state → Prop where
  | step {T : TPool Λ} {D : Delays} {σ : Λ.state} (I T' σ' D') :
    I ≠ [] → FairPoolSteps p T D σ I T' D' σ' →
    FairDivDelayTC p T' D' σ' → FairDivDelayTC p T D σ

attribute [rocq_alias simuliris.simulation.fairness.fair_div_delay_tc_step] FairDivDelayTC.step

@[rocq_alias simuliris.simulation.fairness.fair_pool_step_iff]
theorem fair_pool_step_iff (p : Prog Λ) (T D σ i T' D' σ') :
    FairPoolStep p T D σ i T' D' σ' ↔ PoolStep p T σ i T' σ' ∧ StepDecr i D D' := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hs, hd⟩
    exact ⟨hs, hd⟩
  · exact fun ⟨hs, hd⟩ => .take _ _ _ _ _ _ _ hs hd

@[rocq_alias simuliris.simulation.fairness.fair_pool_step_inv]
theorem fair_pool_step_inv (p : Prog Λ) (T σ D i T' σ' D') (h : FairPoolStep p T D σ i T' D' σ') :
    ∃ e e' efs, PrimStep p e σ e' σ' efs ∧ T[i]? = some e ∧
      T' = T.set i e' ++ efs ∧ StepDecr i D D' := by
  cases h with
  | take _ _ _ _ _ _ _ hs hd =>
    obtain ⟨e, e', efs, hp, hlook, ht⟩ := (pool_step_iff p _ _ _ _ _).mp hs
    exact ⟨e, e', efs, hp, hlook, ht, hd⟩

@[rocq_alias simuliris.simulation.fairness.fair_pool_steps_concat]
theorem fair_pool_steps_concat (p : Prog Λ) (T D σ I T' D' σ' J T''' D''' σ''')
    (h : FairPoolSteps p T D σ I T' D' σ') (h' : FairPoolSteps p T' D' σ' J T''' D''' σ''') :
    FairPoolSteps p T D σ (I ++ J) T''' D''' σ''' := by
  induction h with
  | noSteps => exact h'
  | doSteps _ _ _ _ _ _ _ _ _ _ _ hd hs _ ih =>
    exact .doSteps _ _ _ _ _ _ _ _ _ _ _ hd hs (ih h')

@[rocq_alias simuliris.simulation.fairness.fair_pool_steps_delays_for_start]
theorem fair_pool_steps_delays_for_start (p : Prog Λ) (T D σ I T' D' σ')
    (h : FairPoolSteps p T D σ I T' D' σ') : DelaysFor T D := by
  cases h <;> assumption

@[rocq_alias simuliris.simulation.fairness.fair_pool_steps_delays_for_end]
theorem fair_pool_steps_delays_for_end (p : Prog Λ) (T D σ I T' D' σ')
    (h : FairPoolSteps p T D σ I T' D' σ') : DelaysFor T' D' := by
  induction h <;> assumption

/-! The single-step and nonempty-trace versions of delay fairness. -/

@[rocq_alias simuliris.simulation.fairness.fair_div_delays_for]
theorem fair_div_delays_for (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) : DelaysFor T D := by
  cases h
  assumption

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_tc_insert_steps]
theorem fair_div_delay_tc_insert_steps (p : Prog Λ) (T D σ I T' D' σ')
    (hs : FairPoolSteps p T D σ I T' D' σ') (h : FairDivDelayTC p T' D' σ') :
    FairDivDelayTC p T D σ := by
  cases h with
  | step J U τ E hne hs' hd =>
    refine .step p (I ++ J) U τ E ?_ (fair_pool_steps_concat p _ _ _ _ _ _ _ _ _ _ _ hs hs') hd
    cases I <;> simp [hne]

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_tc_fair_div_delay]
theorem fair_div_delay_tc_fair_div_delay (p : Prog Λ) (T D σ) (h : FairDivDelayTC p T D σ) :
    FairDivDelay p T D σ := by
  refine FairDivDelay.coinduct p (FairDivDelayTC p) ?_ T D σ h
  intro U E τ htc
  cases htc with
  | step I U' τ' E' hne hs hd =>
    cases hs with
    | noSteps => exact (hne rfl).elim
    | doSteps _ _ _ _ _ _ _ _ _ _ _ hdel hstep htail =>
      exact ⟨_, _, _, _, hstep, hdel, fair_div_delay_tc_insert_steps p _ _ _ _ _ _ _ htail hd⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_fair_div_delay_tc]
theorem fair_div_delay_fair_div_delay_tc (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    FairDivDelayTC p T D σ := by
  refine FairDivDelayTC.coinduct p (FairDivDelay p) ?_ T D σ h
  intro U E τ hd
  cases hd with
  | step i U' E' τ' hs hdel hd' =>
    exact ⟨[i], U', τ', E', by simp, .doSteps _ _ _ _ _ _ _ _ _ _ _ hdel hs
      (.noSteps _ _ _ (fair_div_delays_for p _ _ _ hd')), hd'⟩

/-- Induct on the outstanding set. A step outside that set decreases the
delay of a chosen thread in it, giving the inner induction. -/
@[rocq_alias simuliris.simulation.fairness.fair_div_delay_active_threads_steps]
theorem fair_div_delay_active_threads_steps (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    ∃ T' D' σ' I, activeThreads T ⊆ LawfulSet.ofList I ∧ FairDivDelay p T' D' σ' ∧
      PoolSteps p T σ I T' σ' := by
  suffices ∀ (O : GSet Nat) T D σ, O ⊆ activeThreads T → FairDivDelay p T D σ →
      ∃ T' D' σ' I, O ⊆ LawfulSet.ofList I ∧ FairDivDelay p T' D' σ' ∧ PoolSteps p T σ I T' σ' from
    this _ T D σ LawfulSet.subset_refl h
  clear T D σ h
  intro O
  induction O using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction with
  | h O ihO =>
    intro T D σ hsub hf
    by_cases hempty : O = ∅
    · subst O
      exact ⟨T, D, σ, [], LawfulSet.empty_subset, hf, .refl _ _⟩
    obtain ⟨i, hi⟩ := FiniteSet.set_choose O (mt FiniteSet.size_empty.mp hempty)
    have hdel : DelaysFor T D := by cases hf; assumption
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hdel i (hsub i hi))
    revert T D σ
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro T D σ hsub hf _ hd
      cases hf with
      | step j T' D' σ' hs _ hf' =>
        obtain ⟨hp, hdecr⟩ := (fair_pool_step_iff p _ _ _ _ _ _ _).mp hs
        by_cases hj : j ∈ O
        · have hlt : O \ {j} ⊂ O := by
            apply LawfulSet.ssubset_subset.mpr
            refine ⟨fun _ h => (LawfulSet.mem_diff.mp h).1, fun he => ?_⟩
            have hn : j ∈ O \ {j} := he.symm ▸ hj
            exact (LawfulSet.mem_diff.mp hn).2 (LawfulSet.mem_singleton.mpr rfl)
          have hsub' : O \ {j} ⊆ activeThreads T' := by
            intro k hk
            obtain ⟨h₁, h₂⟩ := LawfulSet.mem_diff.mp hk
            exact activeThreads_step p _ _ _ _ _ hp k (LawfulSet.mem_diff.mpr ⟨hsub k h₁, h₂⟩)
          obtain ⟨T'', D'', σ'', I, hI, hf'', ht⟩ := ihO _ hlt T' D' σ' hsub' hf'
          refine ⟨T'', D'', σ'', j :: I, ?_, hf'', .step _ _ _ _ _ _ _ _ hp ht⟩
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
            apply activeThreads_step p _ _ _ _ _ hp k
            exact LawfulSet.mem_diff.mpr ⟨hsub k hk, fun he => hj (LawfulSet.mem_singleton.mp he ▸ hk)⟩
          obtain ⟨T'', D'', σ'', I, hI, hf'', ht⟩ := ihd d' (Nat.lt_succ_self _) T' D' σ'
            hsub' hf' (fair_div_delays_for p _ _ _ hf') hd'
          refine ⟨T'', D'', σ'', j :: I, ?_, hf'', .step _ _ _ _ _ _ _ _ hp ht⟩
          exact fun k hk => LawfulSet.mem_ofList.mp
            (List.mem_cons.mpr (.inr (LawfulSet.mem_ofList.mpr (hI k hk))))

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_has_active]
theorem fair_div_delay_has_active (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    ∅ ⊂ activeThreads T := by
  cases h with
  | step j _ _ _ hs _ _ =>
    obtain ⟨e, _, _, hp, hlook, _, _⟩ := fair_pool_step_inv p _ _ _ _ _ _ _ hs
    have hj := (activeThreads_spec T j).mpr ⟨e, hlook, val_stuck p _ _ _ _ _ hp⟩
    refine LawfulSet.ssubset_subset.mpr ⟨LawfulSet.empty_subset, fun he => ?_⟩
    rw [← he] at hj
    exact LawfulSet.mem_empty hj

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_fair_div_coind]
theorem fair_div_delay_fair_div_coind (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    FairDivCoind p T σ := by
  refine FairDivCoind.coinduct p (fun U τ => ∃ E, FairDivDelay p U E τ) ?_ T σ ⟨D, h⟩
  rintro U τ ⟨E, hf⟩
  have hact := fair_div_delay_has_active p U E τ hf
  obtain ⟨U', E', τ', I, hsub, hf', hs⟩ := fair_div_delay_active_threads_steps p U E τ hf
  exact ⟨U', τ', I, hs, ⟨hact, hsub⟩, E', hf'⟩

/-! Reconstructing delays backwards from a round. -/

@[rocq_alias simuliris.simulation.fairness.delays_for_trace]
def delaysForTrace : List Nat → Delays → Delays
  | [], D => D
  | i :: I, D => ((delaysForTrace I D).map fun _ => Nat.succ).insert i 0

@[rocq_alias simuliris.simulation.fairness.active_only]
def activeOnly (T : TPool Λ) (D : Delays) : Delays :=
  GMap.filter (fun i _ => decide (i ∈ activeThreads T)) D

@[rocq_alias simuliris.simulation.fairness.trace_delays]
abbrev traceDelays (T : TPool Λ) (I : List Nat) (D : Delays) := activeOnly T (delaysForTrace I D)

@[rocq_alias simuliris.simulation.fairness.pool_step_to_fair_pool_step]
theorem pool_step_to_fair_pool_step (p : Prog Λ) (T σ i T' σ') (D : Delays)
    (h : PoolStep p T σ i T' σ') :
    FairPoolStep p T ((D.map fun _ => Nat.succ).insert i 0) σ i T' D σ' := by
  apply (fair_pool_step_iff p _ _ _ _ _ _ _).mpr
  refine ⟨h, ?_⟩
  intro j n hne hlook
  rw [GMap.lookup_insert_ne hne, Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff] at hlook
  obtain ⟨d, hd, rfl⟩ := hlook
  exact ⟨d, rfl, hd⟩

@[rocq_alias simuliris.simulation.fairness.delays_for_trace_oblivious_single]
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

@[rocq_alias simuliris.simulation.fairness.delays_for_trace_oblivious]
theorem delays_for_trace_oblivious (T : TPool Λ) (I : List Nat) (D₁ D₂ : Delays)
    (h : activeThreads T ⊆ LawfulSet.ofList I) :
    traceDelays T I D₁ = traceDelays T I D₂ := by
  apply GMap.ext
  intro i
  unfold traceDelays activeOnly
  rw [GMap.lookup_filter, GMap.lookup_filter]
  by_cases hi : i ∈ activeThreads T
  · rw [delays_for_trace_oblivious_single i I D₁ D₂ (LawfulSet.mem_ofList.mpr (h i hi))]
  · simp [hi]

@[rocq_alias simuliris.simulation.fairness.delays_for_active_only]
theorem delays_for_active_only (T : TPool Λ) (D : Delays) :
    DelaysFor T (activeOnly T D) ↔ DelaysFor T D := by
  constructor
  · intro hd j hj
    obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp (hd j hj)
    exact Option.isSome_iff_exists.mpr ⟨d, (GMap.lookup_filter_some.mp h).1⟩
  · intro hd j hj
    obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp (hd j hj)
    exact Option.isSome_iff_exists.mpr ⟨d, GMap.lookup_filter_some.mpr ⟨h, decide_eq_true hj⟩⟩

@[rocq_alias simuliris.simulation.fairness.pool_step_delays_for_update]
theorem pool_step_delays_for_update (p : Prog Λ) (T σ i T' σ' D)
    (hs : PoolStep p T σ i T' σ') (hd : DelaysFor T' D) :
    DelaysFor T ((D.map fun _ => Nat.succ).insert i 0) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp
  rw [GMap.lookup_insert_ne he, Std.ExtTreeMap.getElem?_map, Option.isSome_map]
  exact hd j (activeThreads_step p _ _ _ _ _ hs j
    (LawfulSet.mem_diff.mpr ⟨hj, mt LawfulSet.mem_singleton.mp he⟩))

@[rocq_alias simuliris.simulation.fairness.pool_steps_delays_for_update]
theorem pool_steps_delays_for_update (p : Prog Λ) (T σ I T' σ' D)
    (hs : PoolSteps p T σ I T' σ') (hd : DelaysFor T' D) : DelaysFor T (delaysForTrace I D) := by
  induction hs with
  | refl => exact hd
  | step _ _ _ _ _ _ _ _ h _ ih => exact pool_step_delays_for_update p _ _ _ _ _ _ h (ih hd)

@[rocq_alias simuliris.simulation.fairness.pool_steps_to_fair_pool_steps]
theorem pool_steps_to_fair_pool_steps (p : Prog Λ) (T σ I T' σ' D)
    (hs : PoolSteps p T σ I T' σ') (hd : DelaysFor T' D) :
    FairPoolSteps p T (delaysForTrace I D) σ I T' D σ' := by
  induction hs with
  | refl => exact .noSteps _ _ _ hd
  | step _ _ _ _ _ _ _ _ h ht ih =>
    have hd' := pool_steps_delays_for_update p _ _ _ _ _ _ ht hd
    exact .doSteps _ _ _ _ _ _ _ _ _ _ _ (pool_step_delays_for_update p _ _ _ _ _ _ h hd')
      (pool_step_to_fair_pool_step p _ _ _ _ _ _ h) (ih hd)

@[rocq_alias simuliris.simulation.fairness.fair_pool_active_only]
theorem fair_pool_active_only (p : Prog Λ) (T D σ i T' D' σ')
    (h : FairPoolStep p T D σ i T' D' σ') :
    FairPoolStep p T (activeOnly T D) σ i T' (activeOnly T' D') σ' := by
  cases h with
  | take _ _ _ _ _ _ _ hs hdecr =>
    refine .take _ _ _ _ _ _ _ hs ?_
    intro j d hne hact
    obtain ⟨hd, ha⟩ := GMap.lookup_filter_some.mp hact
    obtain ⟨d', rfl, hd'⟩ := hdecr j d hne hd
    refine ⟨d', rfl, GMap.lookup_filter_some.mpr ⟨hd', decide_eq_true ?_⟩⟩
    exact activeThreads_step p _ _ _ _ _ hs j
      (LawfulSet.mem_diff.mpr ⟨of_decide_eq_true ha, mt LawfulSet.mem_singleton.mp hne⟩)

@[rocq_alias simuliris.simulation.fairness.fair_pool_steps_active_only]
theorem fair_pool_steps_active_only (p : Prog Λ) (T D σ I T' D' σ')
    (h : FairPoolSteps p T D σ I T' D' σ') :
    FairPoolSteps p T (activeOnly T D) σ I T' (activeOnly T' D') σ' := by
  induction h with
  | noSteps _ _ _ hd => exact .noSteps _ _ _ ((delays_for_active_only _ _).mpr hd)
  | doSteps _ _ _ _ _ _ _ _ _ _ _ hd hs _ ih =>
    exact .doSteps _ _ _ _ _ _ _ _ _ _ _ ((delays_for_active_only _ _).mpr hd)
      (fair_pool_active_only p _ _ _ _ _ _ _ hs) ih

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_trace]
theorem fair_div_coind_trace (p : Prog Λ) (T σ) (h : FairDivCoind p T σ) :
    ∃ I T' σ', (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) ∧
      PoolSteps p T σ I T' σ' ∧ FairDivCoind p T' σ' := by
  cases h with
  | step T' σ' I hs hsub hf => exact ⟨I, T', σ', hsub, hs, hf⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_trace_strong]
noncomputable opaque fairDivCoindTraceStrong (div : FairDivCoind p T σ) :
    { I : List Nat // ∃ T' σ', (∅ ⊂ activeThreads T ∧ activeThreads T ⊆ LawfulSet.ofList I) ∧
      PoolSteps p T σ I T' σ' ∧ FairDivCoind p T' σ' } :=
  Classical.indefiniteDescription _ (fair_div_coind_trace p T σ div)

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_delays]
noncomputable def fairDivCoindDelays (div : FairDivCoind p T σ) : Delays :=
  activeOnly T (delaysForTrace (fairDivCoindTraceStrong div).val ∅)

@[rocq_alias simuliris.simulation.fairness.delays_for_delays_for_trace]
theorem delays_for_delays_for_trace (p : Prog Λ) (T σ T' σ' I D)
    (hsub : activeThreads T ⊆ LawfulSet.ofList I) (hs : PoolSteps p T σ I T' σ') :
    DelaysFor T (delaysForTrace I D) := by
  apply (delays_for_active_only _ _).mp
  change DelaysFor T (traceDelays T I D)
  rw [delays_for_trace_oblivious T I D (GMap.ofSet 0 (threads T')) hsub]
  apply (delays_for_active_only _ _).mpr
  apply pool_steps_delays_for_update p _ _ _ _ _ _ hs
  intro j hj
  obtain ⟨e, hlook, _⟩ := (activeThreads_spec T' j).mp hj
  exact Option.isSome_iff_exists.mpr ⟨0, GMap.lookup_ofSet_of_mem
    ((threads_spec T' j).mpr ⟨e, hlook⟩)⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_unfold]
theorem fair_div_coind_unfold (p : Prog Λ) (T σ) (div : FairDivCoind p T σ) :
    ∃ T' σ', ∃ div' : FairDivCoind p T' σ', ∃ I, I ≠ [] ∧
      FairPoolSteps p T (fairDivCoindDelays div) σ I T' (fairDivCoindDelays div') σ' := by
  unfold fairDivCoindDelays
  generalize htr : fairDivCoindTraceStrong div = tr
  obtain ⟨I, T', σ', ⟨hne, hsub⟩, hs, div'⟩ := tr
  refine ⟨T', σ', div', I, ?_, ?_⟩
  · rintro rfl
    have hempty : activeThreads T = ∅ := by
      apply LawfulSet.ext
      intro i
      exact ⟨fun hi => by have := hsub i hi; simp at this, fun hi => (LawfulSet.mem_empty hi).elim⟩
    exact (LawfulSet.ssubset_subset.mp hne).2 hempty.symm
  · let D' := delaysForTrace (fairDivCoindTraceStrong div').val ∅
    change FairPoolSteps p T (traceDelays T I ∅) σ I T' (activeOnly T' D') σ'
    rw [delays_for_trace_oblivious T I ∅ D' hsub]
    apply fair_pool_steps_active_only
    apply pool_steps_to_fair_pool_steps p _ _ _ _ _ _ hs
    obtain ⟨T'', σ'', hsub', hs', _⟩ := (fairDivCoindTraceStrong div').property
    exact delays_for_delays_for_trace p T' σ' T'' σ'' _ ∅ hsub'.2 hs'

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_fair_div_delay_tc]
theorem fair_div_coind_fair_div_delay_tc (p : Prog Λ) (T σ) (div : FairDivCoind p T σ) :
    ∃ D, FairDivDelayTC p T D σ := by
  refine ⟨fairDivCoindDelays div, FairDivDelayTC.coinduct p
    (fun U E τ => ∃ h : FairDivCoind p U τ, E = fairDivCoindDelays h) ?_ _ _ _ ⟨div, rfl⟩⟩
  rintro U E τ ⟨h, rfl⟩
  obtain ⟨U', τ', h', I, hne, hs⟩ := fair_div_coind_unfold p U τ h
  cases I with
  | nil => exact (hne rfl).elim
  | cons i I =>
    cases hs with
    | doSteps _ _ _ _ _ _ _ _ _ _ _ hd hp ht =>
      exact ⟨i :: I, U', τ', _, hne, .doSteps _ _ _ _ _ _ _ _ _ _ _ hd hp ht, h', rfl⟩

/-! A fair execution from a delay-based divergence proof. -/

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_step_inv]
theorem fair_div_delay_step_inv (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    ∃ i T' D' σ', PoolStep p T σ i T' σ' ∧ StepDecr i D D' ∧ DelaysFor T D ∧
      FairDivDelay p T' D' σ' := by
  cases h with
  | step i T' D' σ' hs hd hf =>
    obtain ⟨hp, hdecr⟩ := (fair_pool_step_iff p _ _ _ _ _ _ _).mp hs
    exact ⟨i, T', D', σ', hp, hdecr, hd, hf⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_step_inv_strong]
noncomputable opaque fairDivDelayStepInvStrong (h : FairDivDelay p T D σ) :
    { x : ExecEntry Λ × Delays // FairDivDelay p x.1.pool x.2 x.1.state ∧
      PoolStep p T σ x.1.id x.1.pool x.1.state ∧ StepDecr x.1.id D x.2 ∧ DelaysFor T D } := by
  obtain ⟨i, hi⟩ := Classical.indefiniteDescription _ (fair_div_delay_step_inv p T D σ h)
  obtain ⟨T', ht⟩ := Classical.indefiniteDescription _ hi
  obtain ⟨D', hd⟩ := Classical.indefiniteDescription _ ht
  obtain ⟨σ', hs⟩ := Classical.indefiniteDescription _ hd
  exact ⟨(((T', σ'), i), D'), hs.2.2.2, hs.1, hs.2.1, hs.2.2.1⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec]
noncomputable def fairDivDelayToExec {T : TPool Λ} {D : Delays} {σ : Λ.state}
    (h : FairDivDelay p T D σ) : Nat → ExecEntry Λ
  | 0 => ((T, σ), (fairDivDelayStepInvStrong h).val.1.id)
  | n+1 => fairDivDelayToExec (fairDivDelayStepInvStrong h).property.1 n

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec_succ]
theorem fairDivDelayToExec_succ (h : FairDivDelay p T D σ) (n : Nat) :
    fairDivDelayToExec h (n+1) =
      fairDivDelayToExec (fairDivDelayStepInvStrong h).property.1 n :=
  Eq.refl (fairDivDelayToExec (fairDivDelayStepInvStrong h).property.1 n)

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec_step]
theorem fairDivDelayToExec_step (h : FairDivDelay p T D σ) (n : Nat) :
    PoolStep p (fairDivDelayToExec h n).pool (fairDivDelayToExec h n).state (fairDivDelayToExec h n).id
      (fairDivDelayToExec h (n+1)).pool (fairDivDelayToExec h (n+1)).state := by
  induction n generalizing T D σ with
  | zero => exact (fairDivDelayStepInvStrong h).property.2.1
  | succ n ih =>
    rw [fairDivDelayToExec_succ h (n+1), fairDivDelayToExec_succ h n]
    exact ih (fairDivDelayStepInvStrong h).property.1

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_div_exec]
noncomputable def fairDivDelayToDivExec (h : FairDivDelay p T D σ) : DivExec p T σ where
  theExec := fairDivDelayToExec h
  exec_diverges := ⟨rfl, rfl, fairDivDelayToExec_step h⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec_steps]
theorem fairDivDelayToExec_steps (h : FairDivDelay p T D σ) (i n : Nat) (hlook : D[i]? = some n) :
    ∃ m, m ≤ n ∧ (fairDivDelayToDivExec h m).id = i := by
  induction n generalizing T D σ with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    let s := fairDivDelayStepInvStrong h
    change s.val.1.id = i
    by_cases he : i = s.val.1.id
    · exact he.symm
    · obtain ⟨_, heq, _⟩ := s.property.2.2.1 i 0 he hlook
      contradiction
  | succ n ih =>
    let s := fairDivDelayStepInvStrong h
    by_cases he : i = s.val.1.id
    · exact ⟨0, Nat.zero_le _, he.symm⟩
    obtain ⟨n', heq, hlook'⟩ := s.property.2.2.1 i (n+1) he hlook
    obtain rfl := Nat.succ.inj heq
    obtain ⟨m, hle, hs⟩ := ih s.property.1 hlook'
    exact ⟨m+1, Nat.succ_le_succ hle, hs⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec_advance]
theorem fairDivDelayToExec_advance (h : FairDivDelay p T D σ) (m : Nat) :
    ∃ T' D' σ', ∃ h' : FairDivDelay p T' D' σ',
      ∀ n, fairDivDelayToDivExec h' n = fairDivDelayToDivExec h (m + n) := by
  induction m generalizing T D σ with
  | zero => exact ⟨T, D, σ, h, fun n => by rw [Nat.zero_add]⟩
  | succ m ih =>
    obtain ⟨T', D', σ', h', he⟩ := ih (fairDivDelayStepInvStrong h).property.1
    refine ⟨T', D', σ', h', fun n => ?_⟩
    rw [Nat.succ_add]
    exact he n

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_to_exec_fair]
theorem fairDivDelayToExec_fair (h : FairDivDelay p T D σ) : Fair (fairDivDelayToDivExec h) := by
  rintro i ⟨n, hen⟩ m
  obtain ⟨T', D', σ', h', he⟩ := fairDivDelayToExec_advance h (m+n)
  have hact : i ∈ activeThreads T' := by
    have he₀ := hen (m+n+0) (by omega)
    rw [← he 0] at he₀
    obtain ⟨e, hlook, e', σ'', efs, hp⟩ := he₀
    exact (activeThreads_spec T' i).mpr ⟨e, hlook, val_stuck p e σ' e' σ'' efs hp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (fair_div_delays_for p _ _ _ h' i hact)
  obtain ⟨l, _, hstep⟩ := fairDivDelayToExec_steps h' i k hk
  rw [he] at hstep
  exact ⟨m+n+l, by omega, hstep⟩

/-! ### Relationships between the fairness notions -/

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_delay_iff]
theorem fair_div_coind_delay_iff (p : Prog Λ) (T σ) :
    FairDivCoind p T σ ↔ ∃ D, FairDivDelay p T D σ := by
  constructor
  · intro h
    obtain ⟨D, hd⟩ := fair_div_coind_fair_div_delay_tc p T σ h
    exact ⟨D, fair_div_delay_tc_fair_div_delay p T D σ hd⟩
  · rintro ⟨D, h⟩
    exact fair_div_delay_fair_div_coind p T D σ h

@[rocq_alias simuliris.simulation.fairness.fair_div_delay_traditional]
theorem fair_div_delay_traditional (p : Prog Λ) (T D σ) (h : FairDivDelay p T D σ) :
    FairDiv p T σ :=
  ⟨fairDivDelayToDivExec h, fairDivDelayToExec_fair h⟩

@[rocq_alias simuliris.simulation.fairness.fair_div_coind_traditional]
theorem fair_div_coind_traditional (p : Prog Λ) (T σ) : FairDivCoind p T σ → FairDiv p T σ := by
  rw [fair_div_coind_delay_iff]
  rintro ⟨D, h⟩
  exact fair_div_delay_traditional p T D σ h

@[rocq_alias simuliris.simulation.fairness.fair_div_traditional_coind]
theorem fair_div_traditional_coind (p : Prog Λ) (T σ) (hsafe : PoolSafe p T σ) :
    FairDiv p T σ ↔ FairDivCoind p T σ :=
  ⟨fun h => fair_div_to_fair_div_coind p T σ h hsafe, fair_div_coind_traditional p T σ⟩

end DelayBasedFairness
end Simuliris
