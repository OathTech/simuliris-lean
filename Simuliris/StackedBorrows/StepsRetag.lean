/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_retag.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.StepsForeach
public import Simuliris.StackedBorrows.StepsList
public import Simuliris.StackedBorrows.StepsWf
public import Simuliris.StackedBorrows.StepsProgress

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Properties of access, grants and retagging. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang Stdpp GMap

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top]
def TagOnTop (stks : Stacks) (l : Loc) (t : PtrId) (pm : Permission) : Prop :=
  ∃ prot, stks[l]?.bind List.head? = some ⟨pm, .tagged t, prot⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_preserving]
def ActivePreserving (cids : CallIdSet) (stk stk' : Stack) :=
  ∀ pm t c, c ∈ cids → Item.mk pm t (some c) ∈ stk → Item.mk pm t (some c) ∈ stk'

@[instance_reducible] def activeLE (cids : CallIdSet) : LE Stack := ⟨ActivePreserving cids⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_preserving_preorder]
instance activePreservingPreorder (cids : CallIdSet) : @Std.IsPreorder Stack (activeLE cids) := by
  refine @Std.IsPreorder.mk Stack (activeLE cids) ?_ ?_
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ h₁ h₂ pm t c hc hi => h₂ pm t c hc (h₁ pm t c hc hi)

instance (cs : CallIdSet) : Std.Refl (ActivePreserving cs) :=
  ⟨@Std.IsPreorder.le_refl Stack (activeLE cs) (activePreservingPreorder cs)⟩

instance (cs : CallIdSet) :
    Trans (ActivePreserving cs) (ActivePreserving cs) (ActivePreserving cs) :=
  ⟨fun h₁ h₂ => @Std.IsPreorder.le_trans Stack (activeLE cs) (activePreservingPreorder cs) _ _ _ h₁ h₂⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_preserving_app_mono]
theorem activePreserving_app_mono (cids : CallIdSet) (stk₁ stk₂ stk' : Stack)
    (h : ActivePreserving cids stk₁ stk₂) :
    ActivePreserving cids (stk₁ ++ stk') (stk₂ ++ stk') := by
  intro pm t c hc hi
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp_left (h pm t c hc))

@[rocq_alias simuliris.stacked_borrows.steps_retag.remove_check_active_preserving]
theorem removeCheck_activePreserving (cids : CallIdSet) (stk stk' : Stack) (idx : Nat)
    (h : removeCheck cids stk idx = some stk') : ActivePreserving cids stk stk' := by
  induction stk generalizing idx with
  | nil => cases idx <;> cases h; exact Std.Refl.refl _
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact Std.Refl.refl _
    | succ idx =>
      rw [removeCheck] at h
      split at h <;> try contradiction
      rename_i hp
      intro pm t c hc hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [checkProtector, isActive, hc] at hp
      · exact ih _ h _ _ _ hc hi

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check'_active_preserving]
theorem replaceCheck'_activePreserving (cids : CallIdSet) (acc stk stk' : Stack)
    (h : replaceCheck' cids acc stk = some stk') : ActivePreserving cids stk stk' := by
  induction stk generalizing acc with
  | nil => exact fun _ _ _ _ hi => (List.not_mem_nil hi).elim
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      rename_i hp
      intro pm t c hc hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [checkProtector, isActive, hc] at hp
      · exact ih _ h _ _ _ hc hi
    · intro pm t c hc hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact replaceCheck'_acc_result _ _ _ _ h (List.mem_append_right _ List.mem_cons_self)
      · exact ih _ h _ _ _ hc hi

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check_active_preserving]
theorem replaceCheck_activePreserving (cids : CallIdSet) (stk stk' : Stack)
    (h : replaceCheck cids stk = some stk') : ActivePreserving cids stk stk' :=
  replaceCheck'_activePreserving cids [] stk stk' h

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_active_preserving]
theorem access1_activePreserving (stk stk' : Stack) (kind : AccessKind) (tg : Tag)
    (cids : CallIdSet) (n : Nat) (h : access1 stk kind tg cids = some (n, stk')) :
    ActivePreserving cids stk stk' := by
  rw [access1] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | read =>
    obtain ⟨s, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa only [List.take_append_drop] using activePreserving_app_mono cids (stk.take i)
      s (stk.drop i) (replaceCheck_activePreserving _ _ _ he)
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa only [List.take_append_drop] using activePreserving_app_mono cids (stk.take i)
      s (stk.drop i) (removeCheck_activePreserving _ _ _ _ he)

@[rocq_alias simuliris.stacked_borrows.steps_retag.for_each_access1_active_preserving]
theorem forEach_access1_activePreserving (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat)
    (tg : Tag) (kind : AccessKind) (α' : Stacks)
    (h : forEach α l n false (fun stk => do
      let v ← access1 stk kind tg cids
      return v.2) = some α') :
    ∀ p : Loc, ∀ stk, α[p]? = some stk →
      ∃ stk', α'[p]? = some stk' ∧ ActivePreserving cids stk stk' := by
  obtain ⟨hi, _, ho⟩ := forEach_lookup _ _ _ _ _ h
  intro p stk he
  by_cases same : p.1 = l.1
  · by_cases inside : l.2 ≤ p.2 ∧ p.2 < l.2 + n
    · have eq : p = l +ₗ (p.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc]
        omega
      obtain ⟨s, hs, hf⟩ := hi (p.2 - l.2).toNat stk (by omega) (by rw [← eq, he])
      obtain ⟨⟨k, stk'⟩, ha, hv⟩ := Option.bind_eq_some_iff.mp hf
      rw [← eq] at hs
      cases hv
      exact ⟨_, hs, access1_activePreserving _ _ _ _ _ _ ha⟩
    · rw [ho p ?_]
      · exact ⟨stk, he, Std.Refl.refl _⟩
      intro i lt eq
      apply inside
      rw [eq]
      simp only [shiftLoc]
      omega
  · rw [ho p ?_]
    · exact ⟨stk, he, Std.Refl.refl _⟩
    exact fun _ _ e => same (by rw [e]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_retag.for_each_access1_lookup_inv]
theorem forEach_access1_lookup_inv (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat)
    (tg : Tag) (kind : AccessKind) (α' : Stacks)
    (h : forEach α l n false (fun stk => do
      let v ← access1 stk kind tg cids
      return v.2) = some α') :
    ∀ p : Loc, ∀ stk, α[p]? = some stk →
      ∃ stk', α'[p]? = some stk' ∧
        ((∃ k, access1 stk kind tg cids = some (k, stk')) ∨ α'[p]? = α[p]?) := by
  obtain ⟨hi, _, ho⟩ := forEach_lookup _ _ _ _ _ h
  intro p stk he
  by_cases same : p.1 = l.1
  · by_cases inside : l.2 ≤ p.2 ∧ p.2 < l.2 + n
    · have eq : p = l +ₗ (p.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc]
        omega
      obtain ⟨s, hs, hf⟩ := hi (p.2 - l.2).toNat stk (by omega) (by rw [← eq, he])
      obtain ⟨⟨k, stk'⟩, ha, hv⟩ := Option.bind_eq_some_iff.mp hf
      rw [← eq] at hs
      cases hv
      exact ⟨_, hs, .inl ⟨k, ha⟩⟩
    · rw [ho p ?_]
      · exact ⟨stk, he, .inr rfl⟩
      intro i lt eq
      apply inside
      rw [eq]
      simp only [shiftLoc]
      omega
  · rw [ho p ?_]
    · exact ⟨stk, he, .inr rfl⟩
    exact fun _ _ e => same (by rw [e]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_retag.is_stack_head]
def IsStackHead (it : Item) (stk : Stack) := ∃ stk', stk = it :: stk'

private theorem tagged_not_in_tail {x y : Item} {xs : Stack} {t : PtrId}
    (nd : StackItemTaggedNoDup (x :: xs)) (hx : x.tg = .tagged t) (hy : y.tg = .tagged t)
    (hi : y ∈ xs) : False := by
  have tx : IsTagged x := by rw [IsTagged, hx]; trivial
  have ty : IsTagged y := by rw [IsTagged, hy]; trivial
  rw [StackItemTaggedNoDup, List.filter_cons, ite_eq_left (decide_eq_true tx), List.map_cons,
    List.nodup_cons] at nd
  exact nd.1 (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hi, decide_eq_true ty⟩, hy.trans hx.symm⟩)

@[rocq_alias simuliris.stacked_borrows.steps_retag.sublist_head_preserving]
theorem sublist_head_preserving (t : PtrId) (it it' : Item) (stk stk' : Stack)
    (sub : stk'.Sublist stk) (ht' : it'.tg = .tagged t) (ht : it.tg = .tagged t)
    (hi : it' ∈ stk') (nd : StackItemTaggedNoDup stk) (hd : IsStackHead it stk) :
    IsStackHead it stk' := by
  induction sub with
  | slnil => contradiction
  | cons_cons x _ _ =>
    obtain ⟨_, he⟩ := hd
    cases he
    exact ⟨_, rfl⟩
  | cons x sub _ =>
    obtain ⟨_, he⟩ := hd
    cases he
    exact (tagged_not_in_tail nd ht ht' (elem_of_list_sublist_proper _ sub hi)).elim

private theorem disabled_nodup {acc stk stk₀ : Stack} {it : Item}
    (nd : StackItemTaggedNoDup (acc ++ ((it :: stk) ++ stk₀))) :
    StackItemTaggedNoDup ((acc ++ [Item.mk .disabled it.tg it.protector]) ++ (stk ++ stk₀)) := by
  rw [List.append_assoc, List.singleton_append, stackItemTaggedNoDup_proper List.perm_append_comm]
  rw [stackItemTaggedNoDup_proper List.perm_append_comm] at nd
  have he : IsTagged ⟨.disabled, it.tg, it.protector⟩ ↔ IsTagged it := Iff.rfl
  by_cases ht : IsTagged it <;>
    simpa only [StackItemTaggedNoDup, List.cons_append, List.filter_cons, decide_eq_true_eq,
      he, ht, ite_true, ite_false, List.map_cons] using nd

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check'_head_preserving]
theorem replaceCheck'_head_preserving (stk stk' acc stk₀ : Stack) (cids : CallIdSet)
    (pm pm' : Permission) (t : PtrId) (opro : Option CallId)
    (nd : StackItemTaggedNoDup (acc ++ (stk ++ stk₀))) (enabled : pm ≠ .disabled)
    (hin : Item.mk pm (.tagged t) opro ∈ stk' ++ stk₀)
    (rc : replaceCheck' cids acc stk = some stk')
    (hd : IsStackHead ⟨pm', .tagged t, opro⟩ (acc ++ (stk ++ stk₀))) :
    IsStackHead ⟨pm', .tagged t, opro⟩ (stk' ++ stk₀) := by
  induction stk generalizing acc with
  | nil => cases rc; exact hd
  | cons it stk ih =>
    rw [replaceCheck'] at rc
    split at rc
    · split at rc <;> try contradiction
      have nd₃ := disabled_nodup nd
      apply ih _ nd₃ rc
      cases acc with
      | cons x xs =>
        obtain ⟨_, he⟩ := hd
        simp only [List.cons_append, List.cons.injEq] at he
        rw [he.1]
        exact ⟨_, rfl⟩
      | nil =>
        obtain ⟨_, he⟩ := hd
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, _⟩ := he
        have hin' : Item.mk .disabled (.tagged t) opro ∈ stk' ++ stk₀ :=
          List.mem_append_left _ (replaceCheck'_acc_result _ _ _ _ rc List.mem_cons_self)
        have nd₄ := replaceCheck'_stackItemTaggedNoDup_2 _ _ _ _ _ rc nd₃
        have eq := stackItemTaggedNoDup_eq _ _ _ _ nd₄ hin hin' rfl rfl
        exact (enabled (congrArg Item.perm eq)).elim
    · apply ih _ _ rc
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using nd

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check_head_preserving]
theorem replaceCheck_head_preserving (stk stk' stk₀ : Stack) (cids : CallIdSet)
    (pm pm' : Permission) (t : PtrId) (opro : Option CallId)
    (nd : StackItemTaggedNoDup (stk ++ stk₀)) (enabled : pm ≠ .disabled)
    (hin : Item.mk pm (.tagged t) opro ∈ stk' ++ stk₀)
    (rc : replaceCheck cids stk = some stk')
    (hd : IsStackHead ⟨pm', .tagged t, opro⟩ (stk ++ stk₀)) :
    IsStackHead ⟨pm', .tagged t, opro⟩ (stk' ++ stk₀) :=
  replaceCheck'_head_preserving _ _ [] _ _ _ _ _ _ nd enabled hin rc hd

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_head_preserving]
theorem access1_head_preserving (stk stk' : Stack) (kind : AccessKind) (tg : Tag) (cids : CallIdSet)
    (n : Nat) (pm pm' : Permission) (t : PtrId) (opro : Option CallId)
    (nd : StackItemTaggedNoDup stk) (enabled : pm ≠ .disabled)
    (hin : Item.mk pm (.tagged t) opro ∈ stk') (h : access1 stk kind tg cids = some (n, stk'))
    (hd : IsStackHead ⟨pm', .tagged t, opro⟩ stk) :
    IsStackHead ⟨pm', .tagged t, opro⟩ stk' := by
  rw [access1] at h
  obtain ⟨⟨i, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | read =>
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [← List.take_append_drop i stk] at hd nd
    exact replaceCheck_head_preserving _ _ _ _ _ _ _ _ nd enabled hin hr hd
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have sub : (s ++ stk.drop i).Sublist stk := by
      simpa only [List.take_append_drop] using
        (removeCheck_sublist _ _ _ _ hr).append_right (stk.drop i)
    exact sublist_head_preserving t _ _ _ _ sub rfl rfl hin nd hd

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_SRO_cons_elem_of]
theorem activeSRO_cons_elem_of (t : PtrId) (it : Item) (stk : Stack) :
    t ∈ activeSRO (it :: stk) ↔
      it.perm = .sharedReadOnly ∧ (it.tg = .tagged t ∨ t ∈ activeSRO stk) := by
  rw [activeSRO]
  cases it.perm <;> cases it.tg <;> simp

@[rocq_alias simuliris.stacked_borrows.steps_retag.sublist_active_SRO_preserving]
theorem sublist_activeSRO_preserving (t : PtrId) (it : Item) (stk stk' : Stack)
    (sub : stk'.Sublist stk) (ht : it.tg = .tagged t) (hi : it ∈ stk')
    (nd : StackItemTaggedNoDup stk) (act : t ∈ activeSRO stk) : t ∈ activeSRO stk' := by
  induction sub with
  | slnil => contradiction
  | cons_cons x _ ih =>
    obtain ⟨hp, he⟩ := (activeSRO_cons_elem_of _ _ _).mp act
    refine (activeSRO_cons_elem_of _ _ _).mpr ⟨hp, ?_⟩
    rcases he with eq | hin
    · exact .inl eq
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl ht
    · exact .inr (ih hi (stackItemTaggedNoDup_cons_1 _ _ nd) hin)
  | cons x sub ih =>
    obtain ⟨_, he⟩ := (activeSRO_cons_elem_of _ _ _).mp act
    rcases he with eq | hin
    · exact (tagged_not_in_tail nd eq ht (elem_of_list_sublist_proper _ sub hi)).elim
    · exact ih hi (stackItemTaggedNoDup_cons_1 _ _ nd) hin

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_SRO_tag_eq_elem_of]
theorem activeSRO_tag_eq_elem_of (stk₁ stk₂ : Stack) (t : PtrId)
    (ht : stk₁.map Item.tg = stk₂.map Item.tg)
    (hp : List.Forall₂ (fun p q => p = Permission.sharedReadOnly → q = Permission.sharedReadOnly)
      (stk₁.map Item.perm) (stk₂.map Item.perm))
    (ha : t ∈ activeSRO stk₁) : t ∈ activeSRO stk₂ := by
  induction stk₁ generalizing stk₂ with
  | nil => simp [activeSRO] at ha
  | cons it stk₁ ih =>
    cases stk₂ with
    | nil => contradiction
    | cons it₂ stk₂ =>
      obtain ⟨eq, eqs⟩ := List.cons.inj ht
      cases hp with | cons h₁ h₂ =>
      obtain ⟨pm, hin⟩ := (activeSRO_cons_elem_of _ _ _).mp ha
      refine (activeSRO_cons_elem_of _ _ _).mpr ⟨h₁ pm, ?_⟩
      rcases hin with he | hin
      · exact .inl (eq.symm.trans he)
      · exact .inr (ih _ eqs h₂ hin)

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check'_active_SRO_preserving]
theorem replaceCheck'_activeSRO_preserving (cids : CallIdSet) (acc stk stk' stk₀ : Stack)
    (t : PtrId) (w : Item) (_ht : w.tg = .tagged t) (_hi : w ∈ stk' ++ stk₀)
    (rc : replaceCheck' cids acc stk = some stk')
    (nd : StackItemTaggedNoDup (acc ++ (stk ++ stk₀))) (ha : t ∈ activeSRO (acc ++ (stk ++ stk₀))) :
    t ∈ activeSRO (stk' ++ stk₀) := by
  induction stk generalizing acc with
  | nil => cases rc; exact ha
  | cons it stk ih =>
    rw [replaceCheck'] at rc
    split at rc
    · rename_i hu
      split at rc <;> try contradiction
      have nd₃ := disabled_nodup nd
      apply ih _ rc nd₃
      apply activeSRO_tag_eq_elem_of _ _ _ _ _ ha
      · simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons]
      · simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons]
        apply List.Forall₂.append (List.Forall₂.refl (fun _ h => h) _)
        exact .cons (by rw [hu]; intro h; contradiction) (List.Forall₂.refl (fun _ h => h) _)
    · apply ih _ rc
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using nd
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check_active_SRO_preserving]
theorem replaceCheck_activeSRO_preserving (cids : CallIdSet) (stk stk' stk₀ : Stack)
    (it : Item) (t : PtrId) (ht : it.tg = .tagged t) (hi : it ∈ stk' ++ stk₀)
    (rc : replaceCheck cids stk = some stk') (nd : StackItemTaggedNoDup (stk ++ stk₀))
    (ha : t ∈ activeSRO (stk ++ stk₀)) : t ∈ activeSRO (stk' ++ stk₀) :=
  replaceCheck'_activeSRO_preserving cids [] stk stk' stk₀ t it ht hi rc nd ha

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_active_SRO_preserving]
theorem access1_activeSRO_preserving (stk stk' : Stack) (kind : AccessKind) (tg : Tag) (cids : CallIdSet)
    (n : Nat) (pm : Permission) (t : PtrId) (opro : Option CallId)
    (nd : StackItemTaggedNoDup stk)
    (hin : Item.mk pm (.tagged t) opro ∈ stk') (h : access1 stk kind tg cids = some (n, stk'))
    (hd : t ∈ activeSRO stk) : t ∈ activeSRO stk' := by
  rw [access1] at h
  obtain ⟨⟨i, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | read =>
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [← List.take_append_drop i stk] at hd nd
    exact replaceCheck_activeSRO_preserving _ _ _ _ (Item.mk pm (.tagged t) opro) t
      rfl hin hr nd hd
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have sub : (s ++ stk.drop i).Sublist stk := by
      simpa only [List.take_append_drop] using
        (removeCheck_sublist _ _ _ _ hr).append_right (stk.drop i)
    exact sublist_activeSRO_preserving t ⟨pm, .tagged t, opro⟩ _ _ sub rfl hin nd hd

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_granting_incompatible_head]
theorem findGranting_incompatible_head (stk : Stack) (kind : AccessKind) (t : PtrId) (ti : Tag)
    (idx : Nat) (pm pmi : Permission) (oproi : Option CallId)
    (hd : IsStackHead ⟨pmi, .tagged t, oproi⟩ stk) (hne : Tag.tagged t ≠ ti)
    (h : findGranting stk kind ti = some (idx, pm)) :
    IsStackHead ⟨pmi, .tagged t, oproi⟩ (stk.take idx) := by
  obtain ⟨s, rfl⟩ := hd
  have no : ¬ matchedGrant kind ti ⟨pmi, .tagged t, oproi⟩ := fun g => hne g.2
  rw [findGranting, listFind, ite_eq_right no] at h
  cases he : listFind (matchedGrant kind ti) s with
  | none => rw [he] at h; contradiction
  | some kv =>
    rw [he] at h
    cases h
    exact ⟨_, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_first_write_incompatible_head]
theorem findFirstWriteIncompatible_head (stk : Stack) (pm : Permission) (idx : Nat) (t : Tag)
    (opro : Option CallId) (pmi : Permission) (hd : IsStackHead ⟨pmi, t, opro⟩ stk)
    (ns : pmi ≠ .sharedReadWrite) (h : findFirstWriteIncompatible stk pm = some idx) :
    0 < idx := by
  let it := Item.mk pmi t opro
  obtain ⟨s, rfl⟩ := hd
  cases pm with
  | unique => cases h; exact Nat.succ_pos _
  | sharedReadWrite =>
    obtain ⟨⟨i, found⟩, he⟩ := Option.isSome_iff_exists.mp
      (list_find_elem_of (fun x : Item => x.perm ≠ .sharedReadWrite) (s.reverse ++ [it]) it
        (List.mem_append_right _ List.mem_cons_self) ns)
    rw [findFirstWriteIncompatible, List.reverse_cons, he] at h
    cases h
    have lt := (List.getElem?_eq_some_iff.mp
      ((list_find_Some _ _ i found).mp he).1).choose
    simp only [List.length_append, List.length_reverse, List.length_singleton] at lt
    rw [List.length_cons]
    omega
  | sharedReadOnly | disabled => contradiction

@[rocq_alias simuliris.stacked_borrows.steps_retag.remove_check_incompatible_items]
theorem removeCheck_incompatible_items (cids : CallIdSet) (stk stk' stk₀ : Stack) (n : Nat)
    (it : Item) (i : Nat) (t : PtrId) (nd : StackItemTaggedNoDup (stk ++ stk₀))
    (ht : it.tg = .tagged t) (hi : stk[i]? = some it) (lt : i < n)
    (h : removeCheck cids stk n = some stk') :
    ∀ it' : Item, it'.tg = .tagged t → it' ∈ stk' ++ stk₀ → False := by
  induction n generalizing i stk stk₀ with
  | zero => omega
  | succ n ih =>
    cases stk with
    | nil => contradiction
    | cons x stk =>
      rw [removeCheck] at h
      split at h <;> try contradiction
      cases i with
      | zero =>
        cases hi
        have sub := (removeCheck_sublist _ _ _ _ h).append_right stk₀
        exact fun _ ht' hin => tagged_not_in_tail nd ht ht' (elem_of_list_sublist_proper _ sub hin)
      | succ i =>
        exact ih stk stk₀ i (stackItemTaggedNoDup_cons_1 _ _ nd) hi (by omega) h

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_write_remove_incompatible_head]
theorem access1_write_remove_incompatible_head (stk : Stack) (t : Tag) (ti : PtrId)
    (cids : CallIdSet) (n : Nat) (stk' : Stack) (nd : StackItemTaggedNoDup stk)
    (hd : ∃ oproi, IsStackHead ⟨.unique, .tagged ti, oproi⟩ stk)
    (h : access1 stk .write t cids = some (n, stk')) (hne : Tag.tagged ti ≠ t) :
    ∀ pm opro, Item.mk pm (.tagged ti) opro ∈ stk' → False := by
  rw [access1] at h
  obtain ⟨⟨i, pi⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨idx, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨oproi, hd⟩ := hd
  have hd' := findGranting_incompatible_head _ _ _ _ _ _ _ _ hd hne hg
  have lt := findFirstWriteIncompatible_head _ _ _ _ _ _ hd' (by simp) hx
  rw [← List.take_append_drop i stk] at nd
  intro pm opro
  have he : (stk.take i)[0]? = some ⟨.unique, .tagged ti, oproi⟩ := by
    obtain ⟨_, eq⟩ := hd'
    rw [eq]
    rfl
  exact removeCheck_incompatible_items _ _ _ _ idx _ 0 ti nd rfl he lt hr
    ⟨pm, .tagged ti, opro⟩ rfl

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check'_incompatible_items]
theorem replaceCheck'_incompatible_items (cids : CallIdSet) (acc stk stk' stk₀ : Stack)
    (it : Item) (t : PtrId) (nd : StackItemTaggedNoDup (acc ++ (stk ++ stk₀)))
    (ht : it.tg = .tagged t) (hu : it.perm = .unique) (hi : it ∈ stk)
    (rc : replaceCheck' cids acc stk = some stk') :
    ∀ it' : Item, it'.tg = .tagged t → it' ∈ stk' ++ stk₀ → it'.perm = .disabled := by
  induction stk generalizing acc with
  | nil => contradiction
  | cons x stk ih =>
    rw [replaceCheck'] at rc
    split at rc
    · split at rc <;> try contradiction
      have nd₃ := disabled_nodup nd
      have hin : Item.mk .disabled x.tg x.protector ∈ stk' ++ stk₀ :=
        List.mem_append_left _ (replaceCheck'_acc_result _ _ _ _ rc
          (List.mem_append_right _ List.mem_cons_self))
      have nd₄ := replaceCheck'_stackItemTaggedNoDup_2 _ _ _ _ _ rc nd₃
      rcases List.mem_cons.mp hi with rfl | hi
      · intro it' ht' hi'
        have eq := stackItemTaggedNoDup_eq _ _ _ t nd₄ hi' hin ht' ht
        exact congrArg Item.perm eq
      · exact ih _ nd₃ hi rc
    · rename_i nh
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (nh hu).elim
      · apply ih _ _ hi rc
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using nd

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check_incompatible_items]
theorem replaceCheck_incompatible_items (cids : CallIdSet) (stk stk' stk₀ : Stack)
    (it : Item) (t : PtrId) (nd : StackItemTaggedNoDup (stk ++ stk₀))
    (ht : it.tg = .tagged t) (hu : it.perm = .unique) (hi : it ∈ stk)
    (rc : replaceCheck cids stk = some stk') :
    ∀ it' : Item, it'.tg = .tagged t → it' ∈ stk' ++ stk₀ → it'.perm = .disabled :=
  replaceCheck'_incompatible_items _ [] _ _ _ _ _ nd ht hu hi rc

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_read_replace_incompatible_head]
theorem access1_read_replace_incompatible_head (stk : Stack) (t : Tag) (ti : PtrId)
    (cids : CallIdSet) (n : Nat) (stk' : Stack) (nd : StackItemTaggedNoDup stk)
    (hd : ∃ oproi, IsStackHead ⟨.unique, .tagged ti, oproi⟩ stk)
    (h : access1 stk .read t cids = some (n, stk')) (hne : Tag.tagged ti ≠ t) :
    ∀ pm opro, Item.mk pm (.tagged ti) opro ∈ stk' → pm = .disabled := by
  rw [access1] at h
  obtain ⟨⟨i, pi⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro pm opro
  obtain ⟨p, hd⟩ := hd
  rw [← List.take_append_drop i stk] at nd
  refine replaceCheck_incompatible_items _ _ _ _ ⟨.unique, .tagged ti, p⟩ ti nd rfl rfl ?_ hr
    ⟨pm, .tagged ti, opro⟩ rfl
  obtain ⟨_, he⟩ := findGranting_incompatible_head _ _ _ _ _ _ _ _ hd hne hg
  rw [he]
  exact List.mem_cons_self

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_SRO_elem_of]
theorem activeSRO_elem_of (t : PtrId) (stk : Stack) (h : t ∈ activeSRO stk) :
    ∃ i : Nat, ∃ it : Item, stk[i]? = some it ∧ it.tg = .tagged t ∧ it.perm = .sharedReadOnly ∧
      ∀ j jt, j < i → stk[j]? = some jt → jt.perm = .sharedReadOnly := by
  induction stk with
  | nil => simp [activeSRO] at h
  | cons x xs ih =>
    cases hx : x.perm <;> simp [activeSRO, hx] at h
    cases ht : x.tg <;> simp [ht] at h
    case' tagged =>
      rcases h with rfl | h
      · exact ⟨0, x, rfl, ht, hx, fun _ _ hj => by omega⟩
    all_goals
      obtain ⟨i, it, hi, ht, hp, earlier⟩ := ih h
      refine ⟨i.succ, it, hi, ht, hp, ?_⟩
      intro j jt lt eq
      cases j with
      | zero => cases eq; exact hx
      | succ j => exact earlier j jt (by omega) eq

@[rocq_alias simuliris.stacked_borrows.steps_retag.active_SRO_elem_of_inv]
theorem activeSRO_elem_of_inv (i : Nat) (it : Item) (t : PtrId) (stk : Stack)
    (hi : stk[i]? = some it) (ht : it.tg = .tagged t) (hp : it.perm = .sharedReadOnly)
    (earlier : ∀ j jt, j < i → stk[j]? = some jt → jt.perm = .sharedReadOnly) :
    t ∈ activeSRO stk := by
  induction stk generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    apply (activeSRO_cons_elem_of _ _ _).mpr
    cases i with
    | zero => cases hi; exact ⟨hp, .inl ht⟩
    | succ i =>
      refine ⟨earlier 0 x (by omega) rfl, .inr (ih i hi ?_)⟩
      exact fun j jt lj => earlier j.succ jt (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_granting_incompatible_active_SRO]
theorem findGranting_incompatible_activeSRO (stk : Stack) (t : Tag) (ti : PtrId)
    (idx : Nat) (pm : Permission) (hd : ti ∈ activeSRO stk)
    (h : findGranting stk .write t = some (idx, pm)) : ti ∈ activeSRO (stk.take idx) := by
  induction stk generalizing idx with
  | nil => simp [activeSRO] at hd
  | cons it stk ih =>
    cases hp : it.perm <;> simp [activeSRO, hp] at hd
    have no : ¬ matchedGrant .write t it := by simp [matchedGrant, hp, grants]
    rw [findGranting, listFind, ite_eq_right no] at h
    cases he : listFind (matchedGrant .write t) stk with
    | none => rw [he] at h; contradiction
    | some kv =>
      rw [he] at h
      cases h
      cases ht : it.tg <;> simp [activeSRO, hp, ht] at hd ⊢
      · exact hd.imp_right fun hin => ih kv.1 hin (by rw [findGranting, he]; rfl)
      · exact ih kv.1 hd (by rw [findGranting, he]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_first_write_incompatible_active_SRO]
theorem findFirstWriteIncompatible_activeSRO (stk : Stack) (pm : Permission) (idx : Nat)
    (h : findFirstWriteIncompatible stk pm = some idx) :
    ∀ t ∈ activeSRO stk, ∃ i : Nat, ∃ it : Item, stk[i]? = some it ∧
      it.perm = .sharedReadOnly ∧ it.tg = .tagged t ∧ i < idx ∧
      ∀ j jt, j < i → stk[j]? = some jt → jt.perm = .sharedReadOnly := by
  intro t ht
  obtain ⟨i, it, hi, he, hp, earlier⟩ := activeSRO_elem_of _ _ ht
  cases pm with
  | unique =>
    cases h
    exact ⟨i, it, hi, hp, he, (List.getElem?_eq_some_iff.mp hi).choose, earlier⟩
  | sharedReadOnly | disabled => contradiction
  | sharedReadWrite =>
    have hn : it.perm ≠ .sharedReadWrite := by simp [hp]
    obtain ⟨⟨n, jt⟩, hf⟩ := Option.isSome_iff_exists.mp
      (list_find_elem_of (fun x : Item => x.perm ≠ .sharedReadWrite) stk.reverse it
        (List.mem_reverse.mpr (List.mem_of_getElem? hi)) hn)
    rw [findFirstWriteIncompatible, hf] at h
    cases h
    refine ⟨i, it, hi, hp, he, ?_, earlier⟩
    obtain ⟨_, _, prev⟩ := (list_find_some_not_earlier _ _ _ _).mp hf
    by_cases le : i + n < stk.length
    · omega
    · obtain ⟨j, hj, len⟩ := reserve_lookup _ _ _ hi
      exact (prev _ _ (by omega) hj hn).elim

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_write_remove_incompatible_active_SRO]
theorem access1_write_remove_incompatible_activeSRO (stk : Stack) (t : Tag) (ti : PtrId)
    (cids : CallIdSet) (n : Nat) (stk' : Stack) (nd : StackItemTaggedNoDup stk)
    (hd : ti ∈ activeSRO stk) (h : access1 stk .write t cids = some (n, stk')) :
    ∀ pm opro, Item.mk pm (.tagged ti) opro ∈ stk' → False := by
  rw [access1] at h
  obtain ⟨⟨i, pi⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨idx, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro pm opro
  have hd' := findGranting_incompatible_activeSRO _ _ _ _ _ hd hg
  obtain ⟨j, it, he, _, ht, lt, _⟩ := findFirstWriteIncompatible_activeSRO _ _ _ hx _ hd'
  rw [← List.take_append_drop i stk] at nd
  exact removeCheck_incompatible_items _ _ _ _ idx it j ti nd ht he lt hr
    ⟨pm, .tagged ti, opro⟩ rfl

@[rocq_alias simuliris.stacked_borrows.steps_retag.access1_incompatible_head_protector]
theorem access1_incompatible_head_protector (stk : Stack) (t : PtrId) (ti : Tag)
    (kind : AccessKind) (cids : CallIdSet) (n : Nat) (stk' : Stack) (c : CallId)
    (hd : IsStackHead ⟨.unique, .tagged t, some c⟩ stk) (active : c ∈ cids)
    (h : access1 stk kind ti cids = some (n, stk')) : ti = .tagged t := by
  by_cases eq : Tag.tagged t = ti
  · exact eq.symm
  rw [access1] at h
  obtain ⟨⟨i, pm⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | read =>
    obtain ⟨s, he, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, hs⟩ := findGranting_incompatible_head _ _ _ _ _ _ _ _ hd eq hg
    change replaceCheck cids (stk.take i) = some s at he
    rw [hs, replaceCheck, replaceCheck'] at he
    simp [checkProtector, isActive, active] at he
  | write =>
    have hd' := findGranting_incompatible_head _ _ _ _ _ _ _ _ hd eq hg
    obtain ⟨idx, hx, h⟩ := Option.bind_eq_some_iff.mp h
    have lt := findFirstWriteIncompatible_head _ _ _ _ _ _ hd' (by simp) hx
    obtain ⟨xs, hs⟩ := hd'
    obtain ⟨s, he, _⟩ := Option.bind_eq_some_iff.mp h
    change removeCheck cids (stk.take i) idx = some s at he
    rw [hs] at he
    cases idx with
    | zero => omega
    | succ n =>
      rw [removeCheck] at he
      simp [checkProtector, isActive, active] at he

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_unique_head_access]
theorem tag_unique_head_access (cids : CallIdSet) (stk : Stack) (t : Tag)
    (opro : Option CallId) (kind : AccessKind) (hd : IsStackHead ⟨.unique, t, opro⟩ stk) :
    ∃ n, access1 stk kind t cids = some (n, stk) := by
  obtain ⟨s, eq⟩ := hd
  have hf : listFind (matchedGrant kind t) stk = some (0, ⟨.unique, t, opro⟩) := by
    apply (list_find_some_not_earlier _ _ _ _).mpr
    refine ⟨by rw [eq]; rfl, ⟨?_, rfl⟩, fun _ _ lt => by omega⟩
    cases kind <;> rfl
  have hg : findGranting stk kind t = some (0, .unique) := by rw [findGranting, hf]; rfl
  rw [access1, hg]
  exact ⟨0, by cases kind <;> rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check'_preserve]
theorem replaceCheck'_preserve (cids : CallIdSet) (acc stk : Stack)
    (h : ∀ it ∈ stk, it.perm ≠ .unique) : replaceCheck' cids acc stk = some (acc ++ stk) := by
  induction stk generalizing acc with
  | nil => simp [replaceCheck']
  | cons x stk ih =>
    rw [replaceCheck', ite_eq_right (h x List.mem_cons_self),
      ih _ (fun _ hi => h _ (List.mem_cons_of_mem _ hi)), List.append_assoc, List.singleton_append]

@[rocq_alias simuliris.stacked_borrows.steps_retag.replace_check_preserve]
theorem replaceCheck_preserve (cids : CallIdSet) (stk : Stack)
    (h : ∀ it ∈ stk, it.perm ≠ .unique) : replaceCheck cids stk = some stk :=
  replaceCheck'_preserve cids [] stk h

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_SRO_top_access]
theorem tag_SRO_top_access (cids : CallIdSet) (stk : Stack) (t : PtrId)
    (hin : t ∈ activeSRO stk) :
    ∃ n, access1 stk .read (.tagged t) cids = some (n, stk) := by
  obtain ⟨i, it, hi, ht, hp, earlier⟩ := activeSRO_elem_of _ _ hin
  have grantIt : matchedGrant .read (.tagged t) it := ⟨by rw [hp]; rfl, ht⟩
  obtain ⟨⟨n, jt⟩, he⟩ := Option.isSome_iff_exists.mp
    (list_find_elem_of _ _ _ (List.mem_of_getElem? hi) grantIt)
  have hg : findGranting stk .read (.tagged t) = some (n, jt.perm) := by
    rw [findGranting, he]
    rfl
  rw [access1, hg]
  refine ⟨n, ?_⟩
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [replaceCheck_preserve]
  · simp only [Option.bind_some, List.take_append_drop]
    rfl
  · obtain ⟨hn, _, lt⟩ := (list_find_some_not_earlier _ _ _ _).mp he
    have le : n ≤ i := by
      by_cases h : n ≤ i
      · exact h
      · exact (lt i it (by omega) hi grantIt).elim
    intro x hx
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    have kl := (List.getElem?_eq_some_iff.mp hk).choose
    rw [List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hn).choose)] at kl
    rw [List.getElem?_take_of_lt kl] at hk
    simp [earlier _ _ (Nat.lt_of_lt_of_le kl le) hk]

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_write]
theorem tagOnTop_write (σ : State) (l : Loc) (tg : PtrId) (stks : Stacks)
    (ht : TagOnTop σ.sst l tg .unique)
    (hw : memoryWritten σ.sst σ.scs l (.tagged tg) 1 = some stks) :
    TagOnTop stks l tg .unique := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp he
  obtain ⟨k, ha⟩ := tag_unique_head_access σ.scs _ (.tagged tg) p .write ⟨xs, rfl⟩
  rw [memoryWritten, forEach, Int.natCast_zero, shiftLoc_zero, hs] at hw
  simp only [Option.bind_eq_bind, Option.bind_some, ha, Option.pure_def] at hw
  cases hw
  refine ⟨p, ?_⟩
  rw [Std.ExtTreeMap.getElem?_insert_self]
  rfl

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_grant_uniq_SRO]
theorem tagOnTop_grant_uniq_SRO (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (uniq : it.perm = .unique ∨ it.perm = .sharedReadOnly)
    (h : grant stk old it cids = some stk') : IsStackHead it stk' := by
  rw [grant] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  rcases uniq with hu | hu <;> rw [hu] at h
  all_goals
    obtain ⟨⟨_, s⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons x xs =>
      simp only [itemInsertDedup]
      split
      · rename_i eq
        rw [eq]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_reborrowN_uniq_SRO]
theorem tagOnTop_reborrowN_uniq_SRO (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat)
    (old : Tag) (tn : PtrId) (pm : Permission) (α' : Stacks) (pro : Option CallId)
    (uniq : pm = .unique ∨ pm = .sharedReadOnly)
    (rb : reborrowN α cids l n old (.tagged tn) pm pro = some α') :
    ∀ i : Nat, i < n → TagOnTop α' (l +ₗ i) tn pm := by
  intro i lt
  unfold reborrowN at rb
  obtain ⟨s, s', _, he, hg⟩ := (forEach_lookup_case_2 _ _ _ _ _ rb).1 _ lt
  obtain ⟨tail, eq⟩ := tagOnTop_grant_uniq_SRO _ _ ⟨pm, .tagged tn, pro⟩ _ _ uniq hg
  exact ⟨pro, Option.bind_eq_some_iff.mpr ⟨s', he, List.head?_eq_some_iff.mpr ⟨tail, eq⟩⟩⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_retag_ref_uniq]
theorem tagOnTop_retagRef_uniq (α : Stacks) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (old : Tag) (T : Ty) (pro : Option CallId) (tn : PtrId) (α' : Stacks) (nxtp' : PtrId)
    (rt : retagRef α cids nxtp l old T (.uniqueRef false) pro =
      some ((.tagged tn, α'), nxtp')) :
    ∀ i : Nat, i < tsize T → TagOnTop α' (l +ₗ i) tn .unique := by
  intro i lt
  cases sz : tsize T with
  | zero => omega
  | succ n =>
    rw [retagRef.eq_def, sz] at rt
    obtain ⟨a, rb, eq⟩ := Option.bind_eq_some_iff.mp rt
    cases eq
    rw [reborrow] at rb
    exact tagOnTop_reborrowN_uniq_SRO _ _ _ _ _ _ _ _ _ (.inl rfl) rb _ lt

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_retag_ref_shr]
theorem tagOnTop_retagRef_shr (α : Stacks) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (old : Tag) (T : Ty) (pro : Option CallId) (tn : PtrId) (α' : Stacks) (nxtp' : PtrId)
    (fr : isFreeze T) (rt : retagRef α cids nxtp l old T .sharedRef pro =
      some ((.tagged tn, α'), nxtp')) :
    ∀ i : Nat, i < tsize T → TagOnTop α' (l +ₗ i) tn .sharedReadOnly := by
  intro i lt
  cases sz : tsize T with
  | zero => omega
  | succ n =>
    rw [retagRef.eq_def, sz] at rt
    obtain ⟨a, rb, eq⟩ := Option.bind_eq_some_iff.mp rt
    cases eq
    simp only [reborrow, visitFreezeSensitive_is_freeze _ _ _ _ fr] at rb
    exact tagOnTop_reborrowN_uniq_SRO _ _ _ _ _ _ _ _ _ (.inr rfl) rb _ lt

@[rocq_alias simuliris.stacked_borrows.steps_retag.tag_on_top_shr_active_SRO]
theorem tagOnTop_shr_activeSRO (α : Stacks) (l : Loc) (t : PtrId)
    (ht : TagOnTop α l t .sharedReadOnly) : ∃ stk, α[l]? = some stk ∧ t ∈ activeSRO stk := by
  obtain ⟨pro, he⟩ := ht
  obtain ⟨stk, hs, h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp h
  exact ⟨_, hs, by simp [activeSRO]⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_nxtp_change]
theorem retag_nxtp_change (α : Stacks) (cids : CallIdSet) (c : CallId) (nxtp : PtrId)
    (l : Loc) (otag ntag : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty)
    (α' : Stacks) (nxtp' : PtrId) (sz : 0 < tsize T)
    (raw : match pk with | .rawPtr _ => rk = .rawRt | _ => True)
    (rt : retag α nxtp cids c l otag rk pk T = some ((ntag, α'), nxtp')) :
    nxtp' = nxtp.succ ∧ match ntag with | .untagged => True | .tagged t => nxtp = t := by
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt sz)
  cases pk
  case' refPtr m => cases m
  case' rawPtr m =>
    change rk = .rawRt at raw
    subst rk
  all_goals
    simp only [retag.eq_def, retagRef.eq_def, he] at rt
    obtain ⟨_, _, rt⟩ := Option.bind_eq_some_iff.mp rt
    cases rt
    exact ⟨rfl, by first | rfl | trivial⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_change_case]
theorem retag_change_case (α : Stacks) (cids : CallIdSet) (c : CallId) (nxtp : PtrId)
    (l : Loc) (otag ntag : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty)
    (α' : Stacks) (nxtp' : PtrId)
    (rt : retag α nxtp cids c l otag rk pk T = some ((ntag, α'), nxtp')) :
    (tsize T = 0 ∧ α' = α ∧ nxtp' = nxtp ∧ ntag = otag) ∨
    0 < tsize T ∧
    match pk, rk with
    | .rawPtr _, .rawRt => True
    | .rawPtr _, _ => α' = α ∧ nxtp' = nxtp ∧ ntag = otag
    | _, _ => True := by
  cases sz : tsize T with
  | zero =>
    cases pk
    case' refPtr m => cases m
    case' rawPtr m => cases rk
    all_goals
      simp only [retag.eq_def, retagRef.eq_def, sz] at rt
      cases rt
      exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | succ n =>
    cases pk
    case' refPtr m => cases m
    case' rawPtr m => cases rk
    all_goals
      refine .inr ⟨Nat.succ_pos _, ?_⟩
      first | trivial | (cases rt; exact ⟨rfl, rfl, rfl⟩)

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_change_tag]
theorem retag_change_tag (α : Stacks) (cids : CallIdSet) (c : CallId) (nxtp : PtrId)
    (l : Loc) (otag ntag : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty)
    (α' : Stacks) (nxtp' : PtrId)
    (rt : retag α nxtp cids c l otag rk pk T = some ((ntag, α'), nxtp')) :
    ntag = otag ∨
    match ntag with | .tagged t => t = nxtp ∧ nxtp' = nxtp.succ | _ => True := by
  rcases retag_change_case _ _ _ _ _ _ _ _ _ _ _ _ rt with ⟨_, _, hn, he⟩ | ⟨sz, eq⟩
  · exact .inl he
  cases pk
  case' rawPtr m =>
    cases rk <;> try exact .inl eq.2.2
  all_goals
    obtain ⟨hn, ht⟩ := retag_nxtp_change _ _ _ _ _ _ _ _ _ _ _ _ sz (by trivial) rt
    right
    cases ntag
    · exact ⟨Eq.symm ht, hn⟩
    · trivial

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_change_nxtp]
theorem retag_change_nxtp (α : Stacks) (cids : CallIdSet) (c : CallId) (nxtp : PtrId)
    (l : Loc) (otag ntag : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty)
    (α' : Stacks) (nxtp' : PtrId)
    (rt : retag α nxtp cids c l otag rk pk T = some ((ntag, α'), nxtp')) :
    nxtp ≤ nxtp' := by
  rcases retag_change_case _ _ _ _ _ _ _ _ _ _ _ _ rt with ⟨_, _, hn, he⟩ | ⟨sz, eq⟩
  · exact Nat.le_of_eq hn.symm
  cases pk
  case' rawPtr m =>
    cases rk <;> try exact Nat.le_of_eq eq.2.1.symm
  all_goals
    obtain ⟨hn, ht⟩ := retag_nxtp_change _ _ _ _ _ _ _ _ _ _ _ _ sz (by trivial) rt
    exact Nat.le_of_lt (by rw [hn]; exact Nat.lt_succ_self _)

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_change_ref_NZST]
theorem retag_change_ref_NZST (α : Stacks) (nxtp : PtrId) (cids : CallIdSet) (c : CallId)
    (l : Loc) (otag : Tag) (rk : RetagKind) (m : Mutability) (T : Ty) (ntag : Tag)
    (α' : Stacks) (nxtp' : PtrId) (sz : 0 < tsize T)
    (rt : retag α nxtp cids c l otag rk (.refPtr m) T = some ((ntag, α'), nxtp')) :
    ntag = .tagged nxtp ∧ nxtp' = nxtp.succ := by
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt sz)
  cases m <;> simp only [retag.eq_def, retagRef.eq_def, he] at rt
  all_goals
    obtain ⟨_, _, rt⟩ := Option.bind_eq_some_iff.mp rt
    cases rt
    exact ⟨rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.unsafe_action_stacks_changed]
theorem unsafeAction_stacks_changed (f : Stacks → Loc → Nat → Bool → Option Stacks) (α : Stacks)
    (l : Loc) (last fsz usz : Nat) (α' : Stacks) (ln cn : Nat)
    (P : Option Stack → Option Stack → Bool → Prop)
    (hf : ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      (∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?) ∧
      (∀ i : Nat, i < n → P α₁[l +ₗ i]? α₂[l +ₗ i]? b))
    (h : unsafeAction f α l last fsz usz = some (α', ln, cn)) :
    last ≤ ln ∧
    (∀ p : Loc, (∀ i : Nat, last ≤ i ∧ i < ln → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    (∀ i : Nat, last ≤ i ∧ i < ln → ∃ b, P α[l +ₗ i]? α'[l +ₗ i]? b) := by
  rw [unsafeAction] at h
  obtain ⟨a₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨out₁, eq₁⟩ := hf _ _ _ _ _ h₁
  obtain ⟨out₂, eq₂⟩ := hf _ _ _ _ _ h₂
  refine ⟨by omega, ?_, ?_⟩
  · intro p ho
    rw [out₂ _ ?_, out₁ _ ?_] <;> intro i hi <;>
      rw [shiftLoc_assoc, ← Int.natCast_add] <;> exact ho _ (by omega)
  · intro i hi
    by_cases lt : i < last + fsz
    · specialize eq₁ (i - last) (by omega)
      rw [shiftLoc_assoc, ← Int.natCast_add, show last + (i-last) = i by omega] at eq₁
      rw [out₂ _ ?_]
      · exact ⟨true, eq₁⟩
      intro j _ he
      rw [shiftLoc_assoc, ← Int.natCast_add] at he
      have := shiftLoc_inj l he
      omega
    · specialize eq₂ (i - (last+fsz)) (by omega)
      rw [shiftLoc_assoc, ← Int.natCast_add, show last + fsz + (i-(last+fsz)) = i by omega] at eq₂
      rw [← out₁ _ ?_]
      · exact ⟨false, eq₂⟩
      intro j hj he
      rw [shiftLoc_assoc, ← Int.natCast_add] at he
      have := shiftLoc_inj l he
      omega

@[rocq_alias simuliris.stacked_borrows.steps_retag.visit_freeze_sensitive'_stacks_changed]
theorem visitFreezeSensitive'_stacks_changed (l : Loc) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (α α' : Stacks) (last cur : Nat) (T : Ty) (l' c' : Nat)
    (P : Option Stack → Option Stack → Bool → Prop) :
    let HF := fun (f : Stacks → Loc → Nat → Bool → Option Stacks) => ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      (∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?) ∧
      (∀ i : Nat, i < n → P α₁[l +ₗ i]? α₂[l +ₗ i]? b)
    let UC := fun (α₁ α₂ : Stacks) (l : Loc) (lo ln : Nat) =>
      lo ≤ ln ∧
      (∀ p : Loc, (∀ i : Nat, lo ≤ i ∧ i < ln → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?) ∧
      (∀ i : Nat, lo ≤ i ∧ i < ln → ∃ b, P α₁[l +ₗ i]? α₂[l +ₗ i]? b)
    HF f → visitFreezeSensitive' l f α last cur T = some (α', l', c') → UC α α' l last l' := by
  intro HF UC
  refine visitFreezeSensitive'.induct
    (fun x i j t => ∀ y k m, HF f → visitFreezeSensitive' l f x i j t = some (y, k, m) → UC x y l i k)
    (fun x i j ts => ∀ y k m, HF f → visitLR l f x i j ts = some (y, k, m) → UC x y l i k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ α last cur T α' l' c'
  · intro x i j n y k m hf h
    rw [visitFreezeSensitive'.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j pk t y k m hf h
    rw [visitFreezeSensitive'.eq_2] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j t y k m hf h
    rw [visitFreezeSensitive'.eq_3] at h
    exact unsafeAction_stacks_changed _ _ _ _ _ _ _ _ _ P hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_4, ite_eq_right fr] at h
    exact unsafeAction_stacks_changed _ _ _ _ _ _ _ _ _ P hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j ts fr ih y k m hf h
    rw [visitFreezeSensitive'.eq_5, ite_eq_right fr] at h
    exact ih _ _ _ hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_6, ite_eq_right fr] at h
    exact unsafeAction_stacks_changed _ _ _ _ _ _ _ _ _ P hf h
  · intro x i j y k m hf h
    rw [visitLR.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun i hi => by omega⟩
  · intro x i j t ts ih₁ ih₂ y k m hf h
    rw [visitLR.eq_2] at h
    obtain ⟨⟨z, p, q⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨le₁, out₁, in₁⟩ := ih₁ _ _ _ hf he
    obtain ⟨le₂, out₂, in₂⟩ := ih₂ (z, p, q) _ _ _ hf h
    dsimp only at le₂ out₂ in₂
    refine ⟨Nat.le_trans le₁ le₂, ?_, ?_⟩
    · intro u hu
      rw [out₂ u ?_, out₁ u ?_] <;> intro r hr <;> exact hu r (by omega)
    · intro r hr
      by_cases ge : p ≤ r
      · rw [← out₁ _ ?_]
        · exact in₂ _ (by omega)
        · exact fun s hs eq => by have := shiftLoc_inj l eq; omega
      · rw [out₂ _ ?_]
        · exact in₁ _ (by omega)
        · exact fun s hs eq => by have := shiftLoc_inj l eq; omega

-- steps_wf.v exports a different theorem with this same basename.
@[rocq_alias simuliris.stacked_borrows.steps_retag.visit_freeze_sensitive_stacks_unchanged]
theorem StepsRetag.visitFreezeSensitive_stacks_unchanged (l : Loc) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (α α' : Stacks) (T : Ty) (P : Option Stack → Option Stack → Bool → Prop)
    (hf : ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      (∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?) ∧
      (∀ i : Nat, i < n → P α₁[l +ₗ i]? α₂[l +ₗ i]? b))
    (h : visitFreezeSensitive l T f α = some α') :
    (∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    (∀ i : Nat, i < tsize T → ∃ b, P α[l +ₗ i]? α'[l +ₗ i]? b) := by
  rw [visitFreezeSensitive] at h
  split at h <;> try contradiction
  rename_i a₁ l₁ c₁ he
  obtain ⟨_, eq⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
  simp only [Nat.zero_add] at eq
  obtain ⟨_, out₁, in₁⟩ := visitFreezeSensitive'_stacks_changed _ _ _ _ _ _ _ _ _ P hf he
  obtain ⟨out₂, in₂⟩ := hf _ _ _ _ _ h
  constructor
  · intro p hp
    rw [out₂ p ?_, out₁ p ?_]
    · exact fun i hi => hp i (by omega)
    · intro i hi
      rw [shiftLoc_assoc, ← Int.natCast_add]
      exact hp _ (by omega)
  · intro i hi
    by_cases lt : i < l₁
    · rw [out₂ _ ?_]
      · exact in₁ _ (by omega)
      · intro j _ e
        rw [shiftLoc_assoc_nat] at e
        have := shiftLoc_inj l e
        omega
    · rw [← out₁ _ ?_]
      · specialize in₂ (i - l₁) (by omega)
        rw [shiftLoc_assoc_nat, show l₁ + (i-l₁) = i by omega] at in₂
        exact ⟨true, in₂⟩
      · exact fun j hj e => by have := shiftLoc_inj l e; omega

@[rocq_alias simuliris.stacked_borrows.steps_retag.reborrowN_lookup_case]
theorem reborrowN_lookup_case (α₁ α₂ : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (old new : Tag)
    (pm : Permission) (protector : Option CallId)
    (rb : reborrowN α₁ cids l n old new pm protector = some α₂) :
    (∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?) ∧
    (∀ i : Nat, i < n → ∃ stk stk', α₁[l +ₗ i]? = some stk ∧ α₂[l +ₗ i]? = some stk' ∧
      let item := Item.mk pm new protector
      grant stk old item cids = some stk') := by
  unfold reborrowN at rb
  obtain ⟨inside, outside⟩ := forEach_lookup_case_2 _ _ _ _ _ rb
  exact ⟨outside, inside⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.reborrowN_visit_freeze_sensitive_case]
theorem reborrowN_visitFreezeSensitive_case (α α' : Stacks) (l : Loc) (T : Ty) (cids : CallIdSet)
    (old new : Tag) (protector : Option CallId) :
    let permB := fun b : Bool => if b then Permission.sharedReadOnly else Permission.sharedReadWrite
    let item := fun b => Item.mk (permB b) new protector
    visitFreezeSensitive l T (fun a p n frozen =>
      reborrowN a cids p n old new (permB frozen) protector) α = some α' →
    (∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    (∀ i : Nat, i < tsize T → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
      ∃ b, grant stk old (item b) cids = some stk') := by
  intro permB item vs
  let P := fun (s s' : Option Stack) (b : Bool) =>
    ∃ stk stk', s = some stk ∧ s' = some stk' ∧ grant stk old (item b) cids = some stk'
  have aux := StepsRetag.visitFreezeSensitive_stacks_unchanged _ _ _ _ _ P (by
    intro a a' p n b hr
    obtain ⟨out, inn⟩ := reborrowN_lookup_case _ _ _ _ _ _ _ _ _ hr
    exact ⟨out, fun i lt => inn _ lt⟩) vs
  · obtain ⟨outside, inside⟩ := aux
    refine ⟨outside, ?_⟩
    intro i lt
    obtain ⟨b, s, s', hs, hs', hg⟩ := inside _ lt
    exact ⟨s, s', hs, hs', b, hg⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.reborrow_Some]
theorem reborrow_Some (α α' : Stacks) (cids : CallIdSet) (l : Loc) (old : Tag) (T : Ty)
    (rk : RefKind) (new : Tag) (protector : Option CallId)
    (rb : reborrow α cids l old T rk new protector = some α') :
    (∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    (∀ i : Nat, i < tsize T → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
      match (generalizing := false) rk with
      | .sharedRef | .rawRef false =>
        ∃ b : Bool, grant stk old
          ⟨if b then .sharedReadOnly else .sharedReadWrite, new, protector⟩ cids = some stk'
      | .uniqueRef false => grant stk old ⟨.unique, new, protector⟩ cids = some stk'
      | .uniqueRef true | .rawRef true =>
        grant stk old ⟨.sharedReadWrite, new, protector⟩ cids = some stk') := by
  cases rk
  case' uniqueRef b => cases b
  case' rawRef b => cases b
  all_goals
    rw [reborrow] at rb
    first
    | exact reborrowN_lookup_case _ _ _ _ _ _ _ _ _ rb
    | exact reborrowN_visitFreezeSensitive_case α α' l T cids old new protector rb

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_ref_Some]
theorem retagRef_Some (α : Stacks) (cids : CallIdSet) (nxtp : PtrId) (l : Loc) (old : Tag)
    (T : Ty) (rk : RefKind) (protector : Option CallId) (new : Tag) (α' : Stacks) (nxtp' : PtrId)
    (rt : retagRef α cids nxtp l old T rk protector = some ((new, α'), nxtp')) :
    (∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    (∀ i : Nat, i < tsize T → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
      match (generalizing := false) rk with
      | .sharedRef | .rawRef false =>
        ∃ b : Bool, grant stk old
          ⟨if b then .sharedReadOnly else .sharedReadWrite, new, protector⟩ cids = some stk'
      | .uniqueRef false => grant stk old ⟨.unique, new, protector⟩ cids = some stk'
      | .uniqueRef true | .rawRef true =>
        grant stk old ⟨.sharedReadWrite, new, protector⟩ cids = some stk') := by
  rw [retagRef.eq_def] at rt
  cases sz : tsize T with
  | zero =>
    rw [sz] at rt
    cases rt
    exact ⟨fun _ _ => rfl, fun _ lt => by omega⟩
  | succ n =>
    rw [sz] at rt
    obtain ⟨a, hr, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    rw [← sz]
    exact reborrow_Some _ _ _ _ _ _ _ _ _ hr

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_Some]
theorem retag_Some (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    (∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]?) ∧
    match (generalizing := false) pk, rk with
    | .refPtr .mutable, _ =>
      ∀ i : Nat, i < tsize T → ∃ stk stk',
        α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
        let protector := addingProtector rk c
        let perm := if isTwoPhase rk then Permission.sharedReadWrite else Permission.unique
        grant stk old ⟨perm, new, protector⟩ cids = some stk'
    | .refPtr .immutable, _ =>
      ∀ i : Nat, i < tsize T → ∃ stk stk',
        α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
        let protector := addingProtector rk c
        ∃ b : Bool, grant stk old
          ⟨if b then .sharedReadOnly else .sharedReadWrite, new, protector⟩ cids = some stk'
    | .rawPtr .mutable, .rawRt =>
      ∀ i : Nat, i < tsize T → ∃ stk stk',
        α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
        grant stk old ⟨.sharedReadWrite, new, none⟩ cids = some stk'
    | .rawPtr .immutable, .rawRt =>
      ∀ i : Nat, i < tsize T → ∃ stk stk',
        α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
        ∃ b : Bool, grant stk old
          ⟨if b then .sharedReadOnly else .sharedReadWrite, new, none⟩ cids = some stk'
    | .boxPtr, _ =>
      ∀ i : Nat, i < tsize T → ∃ stk stk',
        α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
        grant stk old ⟨.unique, new, none⟩ cids = some stk'
    | .rawPtr _, _ => α' = α ∧ nxtp' = nxtp ∧ new = old := by
  cases sz : tsize T with
  | zero =>
    cases pk
    case' refPtr m => cases m
    case' rawPtr m => cases m <;> cases rk
    all_goals
      simp only [retag.eq_def, retagRef.eq_def, sz] at rt
      cases rt
      refine ⟨fun _ _ => rfl, ?_⟩
      first | exact ⟨rfl, rfl, rfl⟩ | exact fun _ lt => by omega
  | succ n =>
    rw [← sz]
    cases pk with
    | refPtr m =>
      cases m
      · cases rk <;> exact retagRef_Some α cids nxtp l old T (.uniqueRef (isTwoPhase _))
          (addingProtector _ c) new α' nxtp' rt
      · exact retagRef_Some α cids nxtp l old T .sharedRef (addingProtector rk c) new α' nxtp' rt
    | rawPtr m =>
      cases m <;> cases rk
      all_goals first
        | exact retagRef_Some α cids nxtp l old T (.rawRef true) none new α' nxtp' rt
        | exact retagRef_Some α cids nxtp l old T (.rawRef false) none new α' nxtp' rt
        | (cases rt; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩)
    | boxPtr => exact retagRef_Some α cids nxtp l old T (.uniqueRef false) none new α' nxtp' rt

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_Some_dom]
theorem retag_Some_dom (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (raw : match pk with | .rawPtr _ => rk = .rawRt | _ => True)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ i : Nat, i < tsize T → l +ₗ i ∈ dom α := by
  intro i lt
  rw [mem_dom]
  obtain ⟨_, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  cases pk
  case' refPtr m => cases m
  case' rawPtr m =>
    change rk = .rawRt at raw
    subst rk
    cases m
  all_goals
    obtain ⟨s, _, hs, _⟩ := eq i lt
    exact Option.isSome_iff_exists.mpr ⟨s, hs⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_Some_Ref]
theorem retag_Some_Ref (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (T : Ty) (m : Mutability) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId) (nz : 0 < tsize T)
    (fr : match m with | .immutable => isFreeze T = true | .mutable => True)
    (nt : rk ≠ .twoPhase)
    (rt : retag α nxtp cids c l old rk (.refPtr m) T = some ((new, α'), nxtp')) :
    ∀ i : Nat, i < tsize T → ∃ stk stk',
      α[l +ₗ i]? = some stk ∧ α'[l +ₗ i]? = some stk' ∧
      let protector := addingProtector rk c
      let pm := match m with | .immutable => Permission.sharedReadOnly | .mutable => Permission.unique
      grant stk old ⟨pm, new, protector⟩ cids = some stk' := by
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nz)
  cases m <;> simp only [retag.eq_def, retagRef.eq_def, he] at rt
  · have n2 : isTwoPhase rk = false := by cases rk <;> first | rfl | contradiction
    rw [n2] at rt
    obtain ⟨_, rb, eq⟩ := Option.bind_eq_some_iff.mp rt
    cases eq
    rw [reborrow] at rb
    exact (reborrowN_lookup_case _ _ _ _ _ _ _ _ _ rb).2
  · obtain ⟨_, rb, eq⟩ := Option.bind_eq_some_iff.mp rt
    cases eq
    rw [reborrow, visitFreezeSensitive_is_freeze _ _ _ _ fr] at rb
    exact (reborrowN_lookup_case _ _ _ _ _ _ _ _ _ rb).2

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_access1]
theorem grant_access1 (stk : Stack) (old : Tag) (new : Item) (cids : CallIdSet) (stk' : Stack)
    (ns : new.perm ≠ .sharedReadWrite) (h : grant stk old new cids = some stk') :
    let kind := if grants new.perm .write then AccessKind.write else AccessKind.read
    (access1 stk kind old cids).isSome := by
  rw [grant] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨s, he, _⟩ := Option.bind_eq_some_iff.mp h
    exact Option.isSome_iff_exists.mpr ⟨s, he⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_singleton_eq]
theorem grant_singleton_eq (it it' : Item) (old : Tag) (cids : CallIdSet) (stk' : Stack)
    (h : grant [it] old it' cids = some stk') : old = it.tg := by
  rw [grant] at h
  obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hf, _⟩ := Option.map_eq_some_iff.mp hg
  generalize (if grants it'.perm .write then AccessKind.write else .read) = kind at hf
  rw [listFind] at hf
  split at hf
  · rename_i he
    exact he.2.symm
  · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_Some_local]
theorem retag_Some_local (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ (p : Loc) t, old ≠ .tagged t → α[p]? = some (initStack (.tagged t)) →
      α'[p]? = some (initStack (.tagged t)) := by
  intro p t ne hs
  obtain ⟨out, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  rcases block_case l p (tsize T) with ho | ⟨i, lt, rfl⟩
  · rw [out _ ho, hs]
  cases pk
  case' refPtr m => cases m
  case' rawPtr m => cases m <;> cases rk <;> try (cases rt; exact hs)
  all_goals
    obtain ⟨s, s', he, _, hg⟩ := eq i lt
    rw [hs] at he
    cases he
    try obtain ⟨b, hg⟩ := hg
    exact (ne (grant_singleton_eq _ _ _ _ _ hg)).elim

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_in_SRW]
theorem grant_in_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet) (stk' : Stack)
    (it₀ : Item) (srw : it.perm = .sharedReadWrite) (ne : it ≠ it₀)
    (h : grant stk old it cids = some stk') (hi : it₀ ∈ stk') : it₀ ∈ stk := by
  rw [grant] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [srw] at h
  obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (List.mem_cons.mp (itemInsertDedup_subseteq _ _ _ hi)).resolve_left (Ne.symm ne)

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_in_non_SRW]
theorem grant_in_non_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet) (stk' : Stack)
    (it₀ : Item) (srw : it.perm ≠ .sharedReadWrite) (ne : it ≠ it₀)
    (nd : it₀.perm ≠ .disabled) (h : grant stk old it cids = some stk') (hi : it₀ ∈ stk') : it₀ ∈ stk := by
  rw [grant] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨⟨n, s⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hin := (List.mem_cons.mp (itemInsertDedup_subseteq s it 0 hi)).resolve_left (Ne.symm ne)
    obtain ⟨it₂, hin₂, ht, hp, perm⟩ := access1_taggedSublist _ _ _ _ _ _ ha _ hin
    specialize perm nd
    have same : it₂ = it₀ := by cases it₂; cases it₀; simp_all only
    exact same ▸ hin₂

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_in_preserve]
theorem grant_in_preserve (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet) (stk' : Stack)
    (it₀ : Item) (ne : it ≠ it₀) (nd : it₀.perm ≠ .disabled)
    (h : grant stk old it cids = some stk') (hi : it₀ ∈ stk') : it₀ ∈ stk := by
  by_cases srw : it.perm = .sharedReadWrite
  · exact grant_in_SRW _ _ _ _ _ _ srw ne h hi
  · exact grant_in_non_SRW _ _ _ _ _ _ srw ne nd h hi

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_item_in]
theorem retag_item_in (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ (p : Loc) (stk' : Stack) (t : PtrId) (it : Item),
      α'[p]? = some stk' → it ∈ stk' → it.tg = .tagged t → it.perm ≠ .disabled → t < nxtp →
        ∃ stk, α[p]? = some stk ∧ it ∈ stk := by
  intro p stk' t it hs hi ht nd lt'
  obtain ⟨out, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  rcases block_case l p (tsize T) with ho | ⟨i, lt, rfl⟩
  · rw [out _ ho] at hs
    exact ⟨_, hs, hi⟩
  obtain ⟨n, sz⟩ := Nat.exists_eq_succ_of_ne_zero (show tsize T ≠ 0 by omega)
  cases pk
  case' refPtr m => cases m
  case' rawPtr m => cases m <;> cases rk <;> try (cases rt; exact ⟨_, hs, hi⟩)
  all_goals
    obtain ⟨s₁, s₂, h₁, h₂, hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    rw [hs] at h₂
    cases h₂
    try obtain ⟨b, hg⟩ := hg
    refine ⟨s₁, h₁, ?_⟩
    first
    | refine grant_in_SRW _ _ _ _ _ _ rfl ?_ hg hi
    | refine grant_in_preserve _ _ _ _ _ _ ?_ nd hg hi
    intro same
    subst it
    simp at ht <;> exact (Nat.ne_of_lt lt') ht.symm

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_granting_Some]
theorem findGranting_Some (stk : Stack) (kind : AccessKind) (bor : Tag) (i : Nat) (pi : Permission)
    (h : findGranting stk kind bor = some (i, pi)) :
    stk[i]?.isSome ∧ ∀ j jt, j < i → stk[j]? = some jt → ¬ (grants jt.perm kind ∧ jt.tg = bor) := by
  obtain ⟨⟨j, it⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨hi, _, earlier⟩ := (list_find_some_not_earlier _ _ _ _).mp hf
  exact ⟨Option.isSome_iff_exists.mpr ⟨_, hi⟩, earlier⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.item_insert_dedup_new]
theorem itemInsertDedup_new (stk : Stack) (new : Item) (i : Nat)
    (nin : new ∉ stk) (hs : stk[i]?.isSome) :
    itemInsertDedup stk new i = stk.take i ++ new :: stk.drop i := by
  cases i with
  | zero =>
    cases stk with
    | nil => rfl
    | cons it stk =>
      rw [itemInsertDedup, ite_eq_right (show new ≠ it from
        fun he => nin (List.mem_cons.mpr (.inl he)))]
      rfl
  | succ i =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [itemInsertDedup, hx]
    cases he : stk[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp he
      have := (List.getElem?_eq_some_iff.mp hx).choose
      omega
    | some it =>
      have ne : new ≠ it := fun e => nin (e.symm ▸ List.mem_of_getElem? he)
      have nx : new ≠ x := fun e => nin (e.symm ▸ List.mem_of_getElem? hx)
      simp only [ne, nx, ite_false, List.append_assoc, List.singleton_append]

@[rocq_alias simuliris.stacked_borrows.steps_retag.item_insert_dedup_case]
theorem itemInsertDedup_case (stk : Stack) (new : Item) (i : Nat) :
    itemInsertDedup stk new i = stk.take i ++ new :: stk.drop i ∨ itemInsertDedup stk new i = stk := by
  cases i with
  | zero =>
    cases stk with
    | nil => exact .inl rfl
    | cons it stk =>
      rw [itemInsertDedup]
      split
      · exact .inr rfl
      · exact .inl rfl
  | succ i =>
    rw [itemInsertDedup]
    cases he : stk[i+1]? with
    | some it =>
      have lt := (List.getElem?_eq_some_iff.mp he).choose
      rw [List.getElem?_eq_getElem (show i < stk.length by omega)]
      simp only [List.append_assoc, List.singleton_append]
      split
      · exact .inr rfl
      · split
        · exact .inr rfl
        · exact .inl rfl
    | none =>
      cases stk[i]? <;> simp only [List.append_assoc, List.singleton_append]
      · exact .inl trivial
      · split
        · exact .inr rfl
        · exact .inl rfl

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_first_write_incompatible_le]
theorem findFirstWriteIncompatible_le (stk : Stack) (p : Permission) (n : Nat)
    (h : findFirstWriteIncompatible stk p = some n) : n ≤ stk.length := by
  cases p
  · cases h; exact Nat.le_refl _
  · rw [findFirstWriteIncompatible] at h
    split at h <;> cases h <;> omega
  · contradiction
  · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_retag.find_granting_lt]
theorem findGranting_lt (stk : Stack) (kind : AccessKind) (t : Tag) (n : Nat) (p : Permission)
    (h : findGranting stk kind t = some (n, p)) : n < stk.length := by
  obtain ⟨⟨i, it⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact (List.getElem?_eq_some_iff.mp ((list_find_Some _ _ _ _).mp hf).1).choose

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_SRO_SRW]
theorem grant_activeSRO_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (srw : it.perm = .sharedReadWrite)
    (h : grant stk old it cids = some stk') (ha : t ∈ activeSRO stk) : t ∈ activeSRO stk' := by
  rw [grant] at h
  obtain ⟨⟨n, pm⟩, fr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [srw] at h
  obtain ⟨idx, fi, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rcases itemInsertDedup_case stk it idx with eq | eq <;> rw [eq]
  case inr => exact ha
  rw [srw] at fr
  change findGranting stk .write old = some (n, pm) at fr
  have ha' := findGranting_incompatible_activeSRO _ _ _ _ _ ha fr
  have len := findGranting_lt _ _ _ _ _ fr
  obtain ⟨j, jt, hj, hp, ht, lt, earlier⟩ := findFirstWriteIncompatible_activeSRO _ _ _ fi _ ha'
  have le := findFirstWriteIncompatible_le _ _ _ fi
  change idx ≤ (stk.take n).length at le
  rw [List.length_take_of_le (Nat.le_of_lt len)] at le
  have hj' : stk[j]? = some jt := by
    change (stk.take n)[j]? = some jt at hj
    rwa [List.getElem?_take_of_lt (show j < n by omega)] at hj
  have eq := List.length_take_of_le (show idx ≤ stk.length by omega)
  refine activeSRO_elem_of_inv j jt t _ ?_ ht hp ?_
  · rw [List.getElem?_append_left (by rw [eq]; exact lt), List.getElem?_take_of_lt lt, hj']
  · intro k kt lk hk
    rw [List.getElem?_append_left (by rw [eq]; omega), List.getElem?_take_of_lt (by omega)] at hk
    apply earlier _ _ lk
    exact (List.getElem?_take_of_lt (show k < n by omega)).trans hk

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_SRO_non_SRW]
theorem grant_activeSRO_non_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (pm : Permission) (opro : Option CallId)
    (nd : StackItemTaggedNoDup stk) (srw : it.perm ≠ .sharedReadWrite) (enabled : it.perm ≠ .disabled)
    (hi : Item.mk pm (.tagged t) opro ∈ stk') (hne : it.tg ≠ .tagged t)
    (h : grant stk old it cids = some stk') (ha : t ∈ activeSRO stk) : t ∈ activeSRO stk' := by
  rw [grant] at h
  obtain ⟨⟨n, pi⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases perm : it.perm <;> try contradiction
  all_goals
    rw [perm] at h
    obtain ⟨⟨j, s⟩, acc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hin : Item.mk pm (.tagged t) opro ∈ s := by
      rcases List.mem_cons.mp (itemInsertDedup_subseteq s it 0 hi) with he | hin
      · exact (hne (by rw [← he])).elim
      · exact hin
  · exact (access1_write_remove_incompatible_activeSRO _ _ _ _ _ _ nd ha acc pm opro hin).elim
  · have ha' := access1_activeSRO_preserving _ _ _ _ _ _ _ _ _ nd hin acc ha
    rcases itemInsertDedup_case s it 0 with he | he <;> rw [he]
    · exact (activeSRO_cons_elem_of _ _ _).mpr ⟨perm, .inr ha'⟩
    · exact ha'

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_SRO_preserving]
theorem grant_activeSRO_preserving (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (pm : Permission) (opro : Option CallId)
    (nd : StackItemTaggedNoDup stk) (enabled : it.perm ≠ .disabled)
    (hi : Item.mk pm (.tagged t) opro ∈ stk') (hne : it.tg ≠ .tagged t)
    (h : grant stk old it cids = some stk') (ha : t ∈ activeSRO stk) : t ∈ activeSRO stk' := by
  by_cases srw : it.perm = .sharedReadWrite
  · exact grant_activeSRO_SRW _ _ _ _ _ _ srw h ha
  · exact grant_activeSRO_non_SRW _ _ _ _ _ _ _ _ nd srw enabled hi hne h ha

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_item_active_SRO_preserving]
theorem retag_item_activeSRO_preserving (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ (p : Loc) (t : PtrId) (stk stk' : Stack) (it : Item),
      StackItemTaggedNoDup stk → α[p]? = some stk → α'[p]? = some stk' →
      it ∈ stk → it ∈ stk' → it.tg = .tagged t → it.perm ≠ .disabled → t < nxtp →
      t ∈ activeSRO stk → t ∈ activeSRO stk' := by
  intro p t stk stk' it nd hs hs' _ hi ht _ lt'
  obtain ⟨out, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  rcases block_case l p (tsize T) with ho | ⟨i, lt, rfl⟩
  · rw [out _ ho, hs] at hs'
    cases hs'
    exact id
  obtain ⟨n, sz⟩ := Nat.exists_eq_succ_of_ne_zero (show tsize T ≠ 0 by omega)
  have ne : Tag.tagged nxtp ≠ .tagged t := fun h => Nat.ne_of_lt lt' (Tag.tagged.inj h).symm
  have hin : Item.mk it.perm (.tagged t) it.protector ∈ stk' := by rw [← ht]; exact hi
  cases pk
  case' refPtr m => cases m
  case' rawPtr m => cases m <;> cases rk <;> try (cases rt; rw [hs] at hs'; cases hs'; exact id)
  all_goals
    obtain ⟨s₁, s₂, h₁, h₂, hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    rw [hs] at h₁
    cases h₁
    rw [hs'] at h₂
    cases h₂
    try obtain ⟨b, hg⟩ := hg
    refine grant_activeSRO_preserving _ _ _ _ _ _ it.perm it.protector nd ?_ hin ?_ hg
    · dsimp only
      first | (split <;> simp) | simp
    · first | exact ne | simp

@[rocq_alias simuliris.stacked_borrows.steps_retag.is_stack_head_app_l]
theorem isStackHead_app_l (it : Item) (stk₁ stk₂ : Stack) (ne : stk₁ ≠ []) :
    IsStackHead it (stk₁ ++ stk₂) ↔ IsStackHead it stk₁ := by
  cases stk₁ with
  | nil => contradiction
  | cons x xs => simp [IsStackHead]

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_head_SRW]
theorem grant_head_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (pro : Option CallId)
    (srw : it.perm = .sharedReadWrite) (ne : Tag.tagged t ≠ old)
    (h : grant stk old it cids = some stk') :
    let it' := Item.mk .unique (.tagged t) pro
    IsStackHead it' stk → IsStackHead it' stk' := by
  intro it' ha
  rw [grant] at h
  obtain ⟨⟨n, pm⟩, fr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [srw] at h
  obtain ⟨idx, fi, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rcases itemInsertDedup_case stk it idx with eq | eq <;> rw [eq]
  case inr => exact ha
  rw [srw] at fr
  change findGranting stk .write old = some (n, pm) at fr
  have ha' := findGranting_incompatible_head _ _ _ _ _ _ _ _ ha ne fr
  have gt := findFirstWriteIncompatible_head _ _ _ _ _ _ ha' (by simp) fi
  have lt := findGranting_lt _ _ _ _ _ fr
  have le := findFirstWriteIncompatible_le _ _ _ fi
  change idx ≤ (stk.take n).length at le
  rw [List.length_take_of_le (Nat.le_of_lt lt)] at le
  have nn : stk.take idx ≠ [] := by
    intro he
    have len := List.length_take_of_le (show idx ≤ stk.length by omega)
    rw [he, List.length_nil] at len
    omega
  rw [← List.take_append_drop idx stk, isStackHead_app_l _ _ _ nn] at ha
  exact (isStackHead_app_l _ _ _ nn).mpr ha

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_head_non_SRW]
theorem grant_head_non_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (pro : Option CallId)
    (srw : it.perm ≠ .sharedReadWrite) (enabled : it.perm ≠ .disabled)
    (ne : Tag.tagged t ≠ old) (nd : StackItemTaggedNoDup stk) (hne : it.tg ≠ .tagged t) :
    let it' := Item.mk .unique (.tagged t) pro
    it' ∈ stk' → grant stk old it cids = some stk' → IsStackHead it' stk → IsStackHead it' stk' := by
  intro it' hi h ha
  rw [grant] at h
  obtain ⟨⟨n, pi⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases perm : it.perm <;> try contradiction
  all_goals
    rw [perm] at h
    obtain ⟨⟨j, s⟩, acc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hin : Item.mk .unique (.tagged t) pro ∈ s := by
      rcases List.mem_cons.mp (itemInsertDedup_subseteq s it 0 hi) with he | hin
      · exact (hne (by rw [← he])).elim
      · exact hin
  · exact (access1_write_remove_incompatible_head _ _ _ _ _ _ nd ⟨pro, ha⟩ acc ne .unique pro hin).elim
  · have dis := access1_read_replace_incompatible_head _ _ _ _ _ _ nd ⟨pro, ha⟩ acc ne .unique pro hin
    contradiction

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_head_preserving]
theorem grant_head_preserving (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : PtrId) (pro : Option CallId) (enabled : it.perm ≠ .disabled)
    (ne : Tag.tagged t ≠ old) (nd : StackItemTaggedNoDup stk) (hne : it.tg ≠ .tagged t) :
    let it' := Item.mk .unique (.tagged t) pro
    it' ∈ stk' → grant stk old it cids = some stk' → IsStackHead it' stk → IsStackHead it' stk' := by
  intro it' hi h ha
  by_cases srw : it.perm = .sharedReadWrite
  · exact grant_head_SRW _ _ _ _ _ _ _ srw ne h ha
  · exact grant_head_non_SRW _ _ _ _ _ _ _ srw enabled ne nd hne hi h ha

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_item_head_preserving]
theorem retag_item_head_preserving (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ (p : Loc) (t : PtrId) (stk stk' : Stack) (pro : Option CallId),
      StackItemTaggedNoDup stk → α[p]? = some stk → α'[p]? = some stk' → Tag.tagged t ≠ old →
      let it' := Item.mk .unique (.tagged t) pro
      it' ∈ stk' → t < nxtp → IsStackHead it' stk → IsStackHead it' stk' := by
  intro p t stk stk' pro nd hs hs' hne it' hi lt'
  obtain ⟨out, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  rcases block_case l p (tsize T) with ho | ⟨i, lt, rfl⟩
  · rw [out _ ho, hs] at hs'
    cases hs'
    exact id
  obtain ⟨n, sz⟩ := Nat.exists_eq_succ_of_ne_zero (show tsize T ≠ 0 by omega)
  have ne : Tag.tagged nxtp ≠ .tagged t := fun h => Nat.ne_of_lt lt' (Tag.tagged.inj h).symm
  cases pk
  case' refPtr m => cases m
  case' rawPtr m => cases m <;> cases rk <;> try (cases rt; rw [hs] at hs'; cases hs'; exact id)
  all_goals
    obtain ⟨s₁, s₂, h₁, h₂, hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    rw [hs] at h₁
    cases h₁
    rw [hs'] at h₂
    cases h₂
    try obtain ⟨b, hg⟩ := hg
    refine grant_head_preserving _ _ _ _ _ _ pro ?_ hne nd ?_ hi hg
    · dsimp only
      first | (split <;> simp) | simp
    · first | exact ne | simp

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_SRW]
theorem grant_active_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet) (stk' : Stack)
    (it' : Item) (srw : it.perm = .sharedReadWrite)
    (h : grant stk old it cids = some stk') (hi : it' ∈ stk) : it' ∈ stk' := by
  rw [grant] at h
  obtain ⟨⟨n, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [srw] at h
  obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rcases itemInsertDedup_case stk it idx with eq | eq <;> rw [eq]
  · rw [← List.take_append_drop idx stk] at hi
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right (List.mem_cons_of_mem _))
  · exact hi

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_non_SRW]
theorem grant_active_non_SRW (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : Tag) (pm : Permission) (c : CallId) (srw : it.perm ≠ .sharedReadWrite)
    (inc : c ∈ cids) (h : grant stk old it cids = some stk') :
    let it' := Item.mk pm t (some c)
    it' ∈ stk → it' ∈ stk' := by
  intro it' hi
  rw [grant] at h
  obtain ⟨⟨n, pi⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨⟨j, s⟩, acc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hin := access1_activePreserving _ _ _ _ _ _ acc pm t c inc hi
    rcases itemInsertDedup_case s it 0 with eq | eq <;> rw [eq]
    · exact List.mem_cons_of_mem _ hin
    · exact hin

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_active_preserving]
theorem grant_active_preserving (stk : Stack) (old : Tag) (it : Item) (cids : CallIdSet)
    (stk' : Stack) (t : Tag) (pm : Permission) (c : CallId)
    (inc : c ∈ cids) (h : grant stk old it cids = some stk') :
    let it' := Item.mk pm t (some c)
    it' ∈ stk → it' ∈ stk' := by
  intro it' hi
  by_cases srw : it.perm = .sharedReadWrite
  · exact grant_active_SRW _ _ _ _ _ _ srw h hi
  · exact grant_active_non_SRW _ _ _ _ _ _ _ _ srw inc h hi

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_item_active_preserving]
theorem retag_item_active_preserving (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet) (l : Loc)
    (old : Tag) (rk : RetagKind) (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks)
    (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old rk pk T = some ((new, α'), nxtp')) :
    ∀ (p : Loc) (stk : Stack) (t : Tag) (c' : CallId) (pm : Permission),
      α[p]? = some stk → c' ∈ cids →
      let it' := Item.mk pm t (some c')
      it' ∈ stk → ∃ stk', α'[p]? = some stk' ∧ it' ∈ stk' := by
  intro p stk t c' pm hs inc it' hi
  obtain ⟨out, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  rcases block_case l p (tsize T) with ho | ⟨i, lt, rfl⟩
  · exact ⟨stk, (out _ ho).trans hs, hi⟩
  obtain ⟨n, sz⟩ := Nat.exists_eq_succ_of_ne_zero (show tsize T ≠ 0 by omega)
  cases pk
  case' refPtr m => cases m
  case' rawPtr m => cases m <;> cases rk <;> try (cases rt; exact ⟨_, hs, hi⟩)
  all_goals
    obtain ⟨s₁, s₂, h₁, h₂, hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    rw [hs] at h₁
    cases h₁
    try obtain ⟨b, hg⟩ := hg
    exact ⟨s₂, h₂, grant_active_preserving _ _ _ _ _ _ _ _ inc hg hi⟩

@[rocq_alias simuliris.stacked_borrows.steps_retag.item_insert_dedup_new_elem_of]
theorem itemInsertDedup_new_elem_of (stk : Stack) (new : Item) (n : Nat) :
    new ∈ itemInsertDedup stk new n := by
  cases n with
  | zero =>
    cases stk with
    | nil => exact List.mem_cons_self
    | cons x xs => rw [itemInsertDedup]; split <;> simp_all
  | succ n =>
    have hin : new ∈ stk.take (n+1) ++ [new] ++ stk.drop (n+1) := by simp
    rw [itemInsertDedup]
    cases h₁ : stk[n]? <;> cases h₂ : stk[n+1]? <;> dsimp only
    · exact hin
    · split
      · rename_i he
        rw [he]
        exact List.mem_of_getElem? h₂
      · exact hin
    · split
      · rename_i he
        rw [he]
        exact List.mem_of_getElem? h₁
      · exact hin
    · split
      · rename_i he
        rw [he]
        exact List.mem_of_getElem? h₁
      · split
        · rename_i he
          rw [he]
          exact List.mem_of_getElem? h₂
        · exact hin

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_elem_of_SRW]
theorem grant_elem_of_SRW (stk : Stack) (old : Tag) (new : Item) (cids : CallIdSet) (stk' : Stack)
    (srw : new.perm = .sharedReadWrite) (h : grant stk old new cids = some stk') : new ∈ stk' := by
  rw [grant] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [srw] at h
  obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact itemInsertDedup_new_elem_of _ _ _

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_elem_of_non_SRW]
theorem grant_elem_of_non_SRW (stk : Stack) (old : Tag) (new : Item) (cids : CallIdSet)
    (stk' : Stack) (srw : new.perm ≠ .sharedReadWrite)
    (h : grant stk old new cids = some stk') : new ∈ stk' := by
  rw [grant] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact itemInsertDedup_new_elem_of _ _ _

@[rocq_alias simuliris.stacked_borrows.steps_retag.grant_elem_of]
theorem grant_elem_of (stk : Stack) (old : Tag) (new : Item) (cids : CallIdSet) (stk' : Stack)
    (h : grant stk old new cids = some stk') : new ∈ stk' := by
  by_cases srw : new.perm = .sharedReadWrite
  · exact grant_elem_of_SRW _ _ _ _ _ srw h
  · exact grant_elem_of_non_SRW _ _ _ _ _ srw h

@[rocq_alias simuliris.stacked_borrows.steps_retag.retag_fn_entry_item_active]
theorem retag_fnEntry_item_active (α : Stacks) (nxtp : PtrId) (c : CallId) (cids : CallIdSet)
    (l : Loc) (old : Tag) (m : Mutability) (T : Ty) (new : Tag) (α' : Stacks) (nxtp' : PtrId)
    (rt : retag α nxtp cids c l old .fnEntry (.refPtr m) T = some ((new, α'), nxtp')) :
    ∀ i : Nat, i < tsize T → ∃ stk' pm, α'[l +ₗ i]? = some stk' ∧
      Item.mk pm new (some c) ∈ stk' ∧ pm ≠ .disabled := by
  intro i lt
  obtain ⟨_, eq⟩ := retag_Some _ _ _ _ _ _ _ _ _ _ _ _ rt
  obtain ⟨n, sz⟩ := Nat.exists_eq_succ_of_ne_zero (show tsize T ≠ 0 by omega)
  cases m with
  | mutable =>
    obtain ⟨s, s', _, hs', hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    exact ⟨s', .unique, hs', grant_elem_of _ _ _ _ _ hg, by simp⟩
  | immutable =>
    obtain ⟨s, s', _, hs', b, hg⟩ := eq i lt
    simp only [retag.eq_def, retagRef.eq_def, sz] at rt
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp rt
    cases he
    exact ⟨s', if b then .sharedReadOnly else .sharedReadWrite, hs',
      grant_elem_of _ _ _ _ _ hg, by cases b <;> simp⟩

end Simuliris.StackedBorrows
