/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_wf.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.StepsForeach
public import Simuliris.StackedBorrows.StepsList
public import Simuliris.StackedBorrows.StepsAccess
import Simuliris.StackedBorrows.Helpers

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Preservation of well-formedness by instrumented steps. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang Stdpp GMap
open Iris.Std (LawfulSet)

@[rocq_alias simuliris.stacked_borrows.steps_wf.wf_init_state]
theorem wf_init_state : StateWf initState := by
  constructor
  · simp [initState]
  · simp [WfStacks, initState]
  · simp [WfNonEmpty, initState]
  · simp [WfCidIncl, initState]

@[rocq_alias simuliris.stacked_borrows.steps_wf.wf_stack_item_mono]
theorem wf_stackItem_mono (α : Stacks) {p p' : PtrId} (hp : p ≤ p') {c c' : CallId}
    (hc : c ≤ c') (wf : WfStacks α p c) : WfStacks α p' c' := by
  intro l stk he
  obtain ⟨incl, nd⟩ := wf _ _ he
  refine ⟨?_, nd⟩
  intro it hi
  obtain ⟨ht, hb⟩ := incl it hi
  constructor
  · cases e : it.tg <;> rw [e] at ht
    · exact Nat.lt_of_lt_of_le ht hp
    · trivial
  · cases e : it.protector <;> rw [e] at hb
    · trivial
    · exact Nat.lt_of_lt_of_le hb hc

@[rocq_alias simuliris.stacked_borrows.steps_wf.wf_mem_tag_mono]
theorem wf_memTag_mono (h : Mem) {p p' : PtrId} (hp : p ≤ p') (wf : WfMemTag h p) :
    WfMemTag h p' := fun _ _ _ he => Nat.lt_of_lt_of_le (wf _ _ _ he) hp

@[rocq_alias simuliris.stacked_borrows.steps_wf.alloc_step_wf]
theorem alloc_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (bor : Tag) (T : Ty)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.alloc l bor T) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.alloc l bor T)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases sz : tsize T with
  | zero =>
    cases ins
    rw [sz]
    exact ⟨wf.dom, wf_stackItem_mono _ (Nat.le_succ _) (Nat.le_refl _) wf.stackItem,
      wf.nonEmpty, wf.cidAgree⟩
  | succ n =>
    cases ins
    rw [sz]
    let l : Loc := (freshBlock h, 0)
    constructor
    · dsimp only
      rw [initStacks_foldr, initMem_foldr]
      exact foldr_gmap_insert_dom h α _ _ _ (fun i : Nat => l +ₗ i) wf.dom
    · dsimp only
      rw [initStacks_foldr]
      intro p stk hs
      rcases foldr_gmap_insert_lookup α _ _ _ (fun i : Nat => l +ₗ i) _ hs with rfl | old
      · refine ⟨?_, stackItemTaggedNoDup_singleton _⟩
        intro si hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨Nat.lt_succ_self _, trivial⟩
      · obtain ⟨hi, nd⟩ := wf.stackItem _ _ old
        refine ⟨?_, nd⟩
        intro si hs
        obtain ⟨lt, hp⟩ := hi _ hs
        refine ⟨?_, hp⟩
        cases e : si.tg <;> rw [e] at lt
        · exact Nat.lt_succ_of_lt lt
        · trivial
    · dsimp only
      rw [initStacks_foldr]
      intro p stk hs
      rcases foldr_gmap_insert_lookup α _ _ _ (fun i : Nat => l +ₗ i) _ hs with rfl | old
      · exact List.cons_ne_nil _ _
      · exact wf.nonEmpty _ _ old
    · exact wf.cidAgree

@[rocq_alias simuliris.stacked_borrows.steps_wf.dealloc_step_wf]
theorem dealloc_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (bor : Tag) (T : Ty)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.dealloc l bor T) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.dealloc l bor T)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins with | dealloc _ _ _ _ acc =>
  rw [memoryDeallocated_delete _ _ _ _ _ _ acc]
  constructor
  · dsimp only
    rw [freeMem_foldr]
    exact foldr_gmap_delete_dom h α _ (fun i : Nat => l +ₗ i) wf.dom
  · intro p stk hs
    exact wf.stackItem _ _ (foldr_gmap_delete_lookup α _ _ (fun i : Nat => l +ₗ i) _ hs)
  · intro p stk hs
    exact wf.nonEmpty _ _ (foldr_gmap_delete_lookup α _ _ (fun i : Nat => l +ₗ i) _ hs)
  · exact wf.cidAgree

@[rocq_alias simuliris.stacked_borrows.steps_wf.copy_step_wf]
theorem copy_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (bor : Tag) (T : Ty) (vl : Value)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.copy l bor T vl) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.copy l bor T vl)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins with | copy _ _ _ _ _ acc =>
  unfold memoryRead at acc
  exact ⟨wf.dom.trans (forEach_dom _ _ _ _ _ acc),
    forEach_access1_stackItem _ _ _ _ _ _ _ _ _ acc wf.stackItem,
    forEach_access1_non_empty _ _ _ _ _ _ _ acc wf.nonEmpty, wf.cidAgree⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.failed_copy_step_wf]
theorem failedCopy_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (bor : Tag) (T : Ty)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.failedCopy l bor T) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.failedCopy l bor T)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins
  exact wf

@[rocq_alias simuliris.stacked_borrows.steps_wf.write_mem_dom]
theorem writeMem_dom (l : Loc) (vl : Value) (h : Mem)
    (defined : ∀ i : Nat, i < vl.length → l +ₗ i ∈ dom h) :
    dom (writeMem l vl h) = dom h := by
  induction vl generalizing l h with
  | nil => rfl
  | cons v vs ih =>
    rw [writeMem, ih]
    · rw [← partialMap_insert]
      exact dom_map_insert_isSome (D := GSet Loc) h l v
        (mem_dom.mp (by rw [← shiftLoc_zero_nat l]; exact defined 0 (by simp)))
    · intro i hi
      rw [dom_insert]
      apply LawfulSet.mem_union.mpr
      right
      rw [show l +ₗ 1 +ₗ i = l +ₗ (1+i : Nat) from shiftLoc_assoc_nat l 1 i]
      exact defined _ (by simp; omega)

@[rocq_alias simuliris.stacked_borrows.steps_wf.write_mem_lookup]
theorem writeMem_lookup (l : Loc) (vl : Value) (h : Mem) :
    (∀ i : Nat, i < vl.length → (writeMem l vl h)[l +ₗ i]? = vl[i]?) ∧
    (∀ l' : Loc, (∀ i : Nat, i < vl.length → l' ≠ l +ₗ i) → (writeMem l vl h)[l']? = h[l']?) := by
  induction vl generalizing l h with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | cons v vs ih =>
    rw [writeMem]
    simp only [List.length_cons]
    obtain ⟨ih₁, ih₂⟩ := ih (l +ₗ 1) (h.insert l v)
    constructor
    · intro i hi
      cases i with
      | zero =>
        rw [shiftLoc_zero_nat, ih₂ _ ?_, Std.ExtTreeMap.getElem?_insert_self]
        · rfl
        · intro j _ e
          rw [shiftLoc_assoc] at e
          have := shiftLoc_inj l ((shiftLoc_zero l).trans e)
          omega
      | succ i =>
        rw [List.getElem?_cons_succ, ← ih₁ _ (by omega), show l +ₗ 1 +ₗ i = l +ₗ (1+i : Nat) from shiftLoc_assoc_nat l 1 i, Nat.add_comm 1]
    · intro l' out
      rw [ih₂ _ ?_, lookup_insert_ne (by simpa using out 0 (by omega))]
      intro i hi
      rw [show l +ₗ 1 +ₗ i = l +ₗ (1+i : Nat) from shiftLoc_assoc_nat l 1 i]
      exact out _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_wf.write_mem_lookup_case]
theorem writeMem_lookup_case (l : Loc) (vl : Value) (h : Mem) (l' : Loc) :
    (∃ i : Nat, i < vl.length ∧ l' = l +ₗ i ∧ (writeMem l vl h)[l +ₗ i]? = vl[i]?) ∨
    ((∀ i : Nat, i < vl.length → l' ≠ l +ₗ i) ∧ (writeMem l vl h)[l']? = h[l']?) := by
  obtain ⟨hi, ho⟩ := writeMem_lookup l vl h
  by_cases same : l'.1 = l.1
  · by_cases inside : l.2 ≤ l'.2 ∧ l'.2 < l.2 + vl.length
    · have eq : l' = l +ₗ (l'.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc]
        omega
      have lt : (l'.2 - l.2).toNat < vl.length := by omega
      exact .inl ⟨_, lt, eq, hi _ lt⟩
    · have out : ∀ i : Nat, i < vl.length → l' ≠ l +ₗ i := by
        intro i lt e
        apply inside
        rw [e]
        simp only [shiftLoc]
        omega
      exact .inr ⟨out, ho _ out⟩
  · have out : ∀ i : Nat, i < vl.length → l' ≠ l +ₗ i :=
      fun _ _ e => same (by rw [e]; rfl)
    exact .inr ⟨out, ho _ out⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.write_step_wf]
theorem write_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (bor : Tag) (T : Ty) (vl : Value)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.write l bor T vl) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.write l bor T vl)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs with | write _ _ _ _ len defined =>
  cases ins with | write _ _ _ _ _ acc =>
  unfold memoryWritten at acc
  constructor
  · dsimp only
    rw [← forEach_dom _ _ _ _ _ acc, writeMem_dom _ _ _ defined]
    exact wf.dom
  · exact forEach_access1_stackItem _ _ _ _ _ _ _ _ _ acc wf.stackItem
  · exact forEach_access1_non_empty _ _ _ _ _ _ _ acc wf.nonEmpty
  · exact wf.cidAgree

@[rocq_alias simuliris.stacked_borrows.steps_wf.initcall_step_wf]
theorem initCall_step_wf (σ σ' : State) (e e' : Expr) (n : CallId)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.initCall n) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.initCall n)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins
  refine ⟨wf.dom, ?_, wf.nonEmpty, ?_⟩
  · intro l stk hs
    refine ⟨?_, (wf.stackItem _ _ hs).2⟩
    intro si hi
    obtain ⟨ht, hp⟩ := (wf.stackItem _ _ hs).1 si hi
    refine ⟨ht, ?_⟩
    cases e : si.protector <;> rw [e] at hp
    · trivial
    · exact Nat.lt_succ_of_lt hp
  · intro c hc
    rcases LawfulSet.mem_union.mp hc with hn | ho
    · obtain rfl := Iris.Std.mem_singleton.mp hn
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (wf.cidAgree _ ho)

@[rocq_alias simuliris.stacked_borrows.steps_wf.endcall_step_wf]
theorem endCall_step_wf (σ σ' : State) (e e' : Expr) (n : CallId)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.endCall n) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.endCall n)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins
  refine ⟨wf.dom, ?_, wf.nonEmpty, ?_⟩
  · intro l stk hs
    exact ⟨fun _ hi => (wf.stackItem _ _ hs).1 _ hi, (wf.stackItem _ _ hs).2⟩
  · intro c hc
    exact wf.cidAgree _ (LawfulSet.mem_diff.mp hc).1

@[rocq_alias simuliris.stacked_borrows.steps_wf.tag_value_included_trans]
theorem tagValueIncluded_trans (tg : Tag) {p p' : PtrId} (hp : p ≤ p') (h : tg <t p) :
    tg <t p' := by
  cases tg with
  | tagged _ => exact Nat.lt_of_lt_of_le h hp
  | untagged => trivial

@[rocq_alias simuliris.stacked_borrows.steps_wf.retag_ref_nxtp_mono]
theorem retagRef_nxtp_mono (α : Stacks) (cids : CallIdSet) (nxtp : PtrId) (l : Loc) (bor : Tag)
    (T : Ty) (kind : RefKind) (bar : Option CallId) (bor' : Tag) (α' : Stacks) (nxtp' : PtrId)
    (h : retagRef α cids nxtp l bor T kind bar = some ((bor', α'), nxtp')) :
    nxtp ≤ nxtp' := by
  unfold retagRef at h
  split at h
  · cases h
    exact Nat.le_refl _
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact Nat.le_succ _

@[rocq_alias simuliris.stacked_borrows.steps_wf.retag_ref_nxtp_bor_mono]
theorem retagRef_nxtp_bor_mono (α : Stacks) (cids : CallIdSet) (nxtp : PtrId) (l : Loc) (bor : Tag)
    (T : Ty) (kind : RefKind) (bar : Option CallId) (bor' : Tag) (α' : Stacks) (nxtp' : PtrId)
    (h : retagRef α cids nxtp l bor T kind bar = some ((bor', α'), nxtp'))
    (hb : bor <t nxtp) : bor' <t nxtp' := by
  unfold retagRef at h
  split at h
  · cases h
    exact hb
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases kind <;> simp [tagIncluded]

@[rocq_alias simuliris.stacked_borrows.steps_wf.item_insert_dedup_non_empty]
theorem itemInsertDedup_non_empty (stk : Stack) (new : Item) (n : Nat) (ne : stk ≠ []) :
    itemInsertDedup stk new n ≠ [] := by
  cases n with
  | zero =>
    cases stk with
    | nil => contradiction
    | cons x xs => rw [itemInsertDedup]; split <;> exact List.cons_ne_nil _ _
  | succ n =>
    rw [itemInsertDedup]
    have ins : stk.take (n+1) ++ [new] ++ stk.drop (n+1) ≠ [] := by simp
    split <;> repeat' first | exact ne | exact ins | split

@[rocq_alias simuliris.stacked_borrows.steps_wf.item_insert_dedup_subseteq]
theorem itemInsertDedup_subseteq (stk : Stack) (new : Item) (n : Nat) :
    itemInsertDedup stk new n ⊆ new :: stk := by
  have sub : stk ⊆ new :: stk := fun _ h => List.mem_cons_of_mem _ h
  cases n with
  | zero =>
    cases stk with
    | nil => exact List.Subset.refl _
    | cons x xs => rw [itemInsertDedup]; split <;> first | exact sub | exact List.Subset.refl _
  | succ n =>
    have ins : stk.take (n+1) ++ [new] ++ stk.drop (n+1) ⊆ new :: stk := by
      intro x hx
      rw [List.mem_append, List.mem_append, List.mem_singleton, or_comm (b := x = new), or_assoc] at hx
      rw [List.mem_cons, ← List.take_append_drop (n+1) stk, List.mem_append]
      exact hx
    rw [itemInsertDedup]
    split <;> repeat' first | exact sub | exact ins | split

@[rocq_alias simuliris.stacked_borrows.steps_wf.grant_non_empty]
theorem grant_non_empty (stk : Stack) (bor : Tag) (new : Item) (cids : CallIdSet) (stk' : Stack)
    (h : grant stk bor new cids = some stk') (ne : stk ≠ []) : stk' ≠ [] := by
  rw [grant] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact itemInsertDedup_non_empty _ _ _ ne
  · obtain ⟨⟨_, s⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases s with
    | nil => exact List.cons_ne_nil _ _
    | cons x xs => simp only [itemInsertDedup]; split <;> exact List.cons_ne_nil _ _

@[rocq_alias simuliris.stacked_borrows.steps_wf.tagged_sublist_stack_item_included]
theorem taggedSublist_stackItemIncluded (stk stk' : Stack) (nxtp : PtrId) (nxtc : CallId)
    (sub : TaggedSublist stk' stk) (hi : StackItemIncluded stk nxtp nxtc) :
    StackItemIncluded stk' nxtp nxtc := by
  intro si hs
  obtain ⟨si', hs', ht, hp, _⟩ := sub si hs
  rw [ht, hp]
  exact hi _ hs'

@[rocq_alias simuliris.stacked_borrows.steps_wf.subseteq_stack_item_included]
theorem subseteq_stackItemIncluded (stk stk' : Stack) (nxtp : PtrId) (nxtc : CallId)
    (sub : stk' ⊆ stk) (hi : StackItemIncluded stk nxtp nxtc) :
    StackItemIncluded stk' nxtp nxtc :=
  fun _ hs => hi _ (sub hs)

@[rocq_alias simuliris.stacked_borrows.steps_wf.subseteq_tagged_sublist]
theorem subseteq_taggedSublist (stk stk' : Stack) (sub : stk' ⊆ stk) :
    TaggedSublist stk' stk :=
  fun it hi => ⟨it, sub hi, rfl, rfl, fun _ => rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.tagged_sublist_cons]
theorem taggedSublist_cons (stk : Stack) (new : Item) : TaggedSublist stk (new :: stk) :=
  fun it hi => ⟨it, List.mem_cons_of_mem _ hi, rfl, rfl, fun _ => rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.grant_tagged_sublist]
theorem grant_taggedSublist (stk : Stack) (bor : Tag) (new : Item) (cids : CallIdSet)
    (stk' : Stack) (h : grant stk bor new cids = some stk') : TaggedSublist stk' (new :: stk) := by
  rw [grant] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact subseteq_taggedSublist _ _ (itemInsertDedup_subseteq _ _ _)
  · obtain ⟨⟨_, s⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have sub := access1_taggedSublist _ _ _ _ _ _ ha
    exact Trans.trans (subseteq_taggedSublist _ _ (itemInsertDedup_subseteq s new 0))
      (taggedSublist_app [new] [new] _ _ (Std.Refl.refl _) sub)

@[rocq_alias simuliris.stacked_borrows.steps_wf.for_each_grant]
theorem forEach_grant (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (tg : Tag)
    (new : Item) (α' : Stacks) (h : forEach α l n false (fun stk => grant stk tg new cids) = some α') :
    ∀ l' : Loc, ∀ stk', α'[l']? = some stk' →
      ∃ stk, α[l']? = some stk ∧ TaggedSublist stk' (new :: stk) ∧ (stk ≠ [] → stk' ≠ []) := by
  obtain ⟨_, hi, ho⟩ := forEach_lookup _ _ _ _ _ h
  intro l' stk' he
  by_cases same : l'.1 = l.1
  · by_cases inside : l.2 ≤ l'.2 ∧ l'.2 < l.2 + n
    · have eq : l' = l +ₗ (l'.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc]
        omega
      obtain ⟨stk, hs, hf⟩ := hi (l'.2 - l.2).toNat stk' (by omega) (by rw [← eq, he])
      exact ⟨stk, by rw [← eq] at hs; exact hs, grant_taggedSublist _ _ _ _ _ hf,
        grant_non_empty _ _ _ _ _ hf⟩
    · refine ⟨stk', ?_, taggedSublist_cons _ _, id⟩
      rw [← ho l' ?_, he]
      intro i lt e
      apply inside
      rw [e]
      simp only [shiftLoc]
      omega
  · refine ⟨stk', ?_, taggedSublist_cons _ _, id⟩
    rw [← ho l' ?_, he]
    exact fun _ _ e => same (by rw [e]; rfl)

@[rocq_alias simuliris.stacked_borrows.steps_wf.for_each_grant_non_empty]
theorem forEach_grant_non_empty (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (tg : Tag)
    (new : Item) (α' : Stacks) (h : forEach α l n false (fun stk => grant stk tg new cids) = some α')
    (wf : WfNonEmpty α) : WfNonEmpty α' := by
  intro p s he
  obtain ⟨stk, hs, _, ne⟩ := forEach_grant _ _ _ _ _ _ _ h p s he
  exact ne (wf _ _ hs)

@[rocq_alias simuliris.stacked_borrows.steps_wf.tag_fresh_stack]
def TagFreshStack (t : Tag) (stk : Stack) :=
  match t with
  | .tagged _ => ∀ it ∈ stk, it.tg ≠ t
  | .untagged => True

@[rocq_alias simuliris.stacked_borrows.steps_wf.tag_fresh_stack_app]
theorem tagFreshStack_app (t : Tag) (stk₁ stk₂ : Stack) :
    TagFreshStack t (stk₁ ++ stk₂) ↔ TagFreshStack t stk₁ ∧ TagFreshStack t stk₂ := by
  cases t <;> simp [TagFreshStack, or_imp, forall_and]

@[rocq_alias simuliris.stacked_borrows.steps_wf.replace_check'_tag_fresh_stack]
theorem replaceCheck'_tagFreshStack (cids : CallIdSet) (acc stk stk' : Stack) (new : Tag)
    (h : replaceCheck' cids acc stk = some stk') (fresh : TagFreshStack new (acc ++ stk)) :
    TagFreshStack new stk' := by
  induction stk generalizing acc stk' with
  | nil => cases h; rwa [List.append_nil] at fresh
  | cons it stk ih =>
    rw [replaceCheck'] at h
    split at h
    · split at h <;> try contradiction
      apply ih _ _ h
      cases new with
      | untagged => trivial
      | tagged t =>
        have _sub := replaceCheck'_taggedSublist _ _ _ _ h
        intro si hi
        rcases List.mem_append.mp hi with hi | hi
        · rcases List.mem_append.mp hi with hi | hi
          · exact fresh _ (List.mem_append_left _ hi)
          · obtain rfl := List.mem_singleton.mp hi
            exact fresh it (List.mem_append_right _ List.mem_cons_self)
        · exact fresh _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    · apply ih _ _ h
      simpa only [List.append_assoc, List.singleton_append] using fresh

@[rocq_alias simuliris.stacked_borrows.steps_wf.replace_check_tag_fresh_stack]
theorem replaceCheck_tagFreshStack (cids : CallIdSet) (stk stk' : Stack) (new : Tag)
    (h : replaceCheck cids stk = some stk') (fresh : TagFreshStack new stk) :
    TagFreshStack new stk' :=
  replaceCheck'_tagFreshStack cids [] stk stk' new h fresh

@[rocq_alias simuliris.stacked_borrows.steps_wf.remove_check_tag_fresh_stack]
theorem removeCheck_tagFreshStack (cids : CallIdSet) (stk stk' : Stack) (idx : Nat) (new : Tag)
    (h : removeCheck cids stk idx = some stk') (fresh : TagFreshStack new stk) :
    TagFreshStack new stk' := by
  induction stk generalizing stk' idx with
  | nil => cases idx <;> cases h; exact fresh
  | cons it stk ih =>
    cases idx with
    | zero => cases h; exact fresh
    | succ idx =>
      rw [removeCheck] at h
      split at h <;> try contradiction
      exact ih _ _ h ((tagFreshStack_app _ [it] stk).mp fresh).2

@[rocq_alias simuliris.stacked_borrows.steps_wf.access1_tag_fresh_stack]
theorem access1_tagFreshStack (stk : Stack) (kind : AccessKind) (bor : Tag) (cids : CallIdSet)
    (n : Nat) (stk₁ : Stack) (new : Tag) (h : access1 stk kind bor cids = some (n, stk₁))
    (fresh : TagFreshStack new stk) : TagFreshStack new stk₁ := by
  rw [access1] at h
  obtain ⟨gip, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, it⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨_, _⟩ := (list_find_some_not_earlier _ _ i it).mp hf
  rw [← List.take_append_drop i stk, tagFreshStack_app] at fresh
  cases kind with
  | read =>
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact (tagFreshStack_app _ _ _).mpr ⟨replaceCheck_tagFreshStack _ _ _ _ hr fresh.1, fresh.2⟩
  | write =>
    obtain ⟨idx, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact (tagFreshStack_app _ _ _).mpr ⟨removeCheck_tagFreshStack _ _ _ _ _ hr fresh.1, fresh.2⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.stack_item_tagged_NoDup_tag_fresh_cons]
theorem stackItemTaggedNoDup_tagFresh_cons (new : Item) (stk : Stack)
    (fresh : TagFreshStack new.tg stk) (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup (new :: stk) := by
  rw [StackItemTaggedNoDup, List.filter_cons]
  split
  · rename_i h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nd⟩
    have itg := of_decide_eq_true h
    unfold IsTagged at itg
    cases e : new.tg <;> rw [e] at fresh itg
    · intro hm
      obtain ⟨it, hi, eq⟩ := List.mem_map.mp hm
      exact fresh it (List.mem_filter.mp hi).1 eq
    · contradiction
  · exact nd

@[rocq_alias simuliris.stacked_borrows.steps_wf.item_insert_dedup_tagged_NoDup]
theorem itemInsertDedup_taggedNoDup (new : Item) (stk : Stack) (n : Nat)
    (fresh : TagFreshStack new.tg stk) (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup (itemInsertDedup stk new n) := by
  cases n with
  | zero =>
    cases stk with
    | nil => exact stackItemTaggedNoDup_singleton _
    | cons x xs =>
      rw [itemInsertDedup]
      split
      · exact nd
      · exact stackItemTaggedNoDup_tagFresh_cons _ _ fresh nd
  | succ n =>
    have ins : StackItemTaggedNoDup (stk.take (n+1) ++ [new] ++ stk.drop (n+1)) := by
      rw [List.append_assoc, List.singleton_append, stackItemTaggedNoDup_proper List.perm_middle,
        List.take_append_drop]
      exact stackItemTaggedNoDup_tagFresh_cons _ _ fresh nd
    rw [itemInsertDedup]
    split <;> repeat' first | exact nd | exact ins | split

@[rocq_alias simuliris.stacked_borrows.steps_wf.grant_stack_item_tagged_NoDup]
theorem grant_stackItemTaggedNoDup (stk : Stack) (bor : Tag) (new : Item) (cids : CallIdSet)
    (stk' : Stack) (fresh : TagFreshStack new.tg stk)
    (h : grant stk bor new cids = some stk') (nd : StackItemTaggedNoDup stk) :
    StackItemTaggedNoDup stk' := by
  rw [grant] at h
  obtain ⟨⟨i, pm⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact itemInsertDedup_taggedNoDup _ _ _ fresh nd
  · obtain ⟨⟨_, s⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact itemInsertDedup_taggedNoDup _ _ _ (access1_tagFreshStack _ _ _ _ _ _ _ ha fresh)
      (access1_stackItemTaggedNoDup _ _ _ _ _ _ ha nd)

@[rocq_alias simuliris.stacked_borrows.steps_wf.tag_fresh]
def TagFresh (t : Tag) (α : Stacks) (l : Loc) (n : Nat) :=
  match t with
  | .tagged _ => ∀ (i : Nat) stk, i < n → α[l +ₗ i]? = some stk → ∀ it ∈ stk, it.tg ≠ t
  | .untagged => True

@[rocq_alias simuliris.stacked_borrows.steps_wf.for_each_grant_stack_item]
theorem forEach_grant_stackItem (α : Stacks) (nxtc : CallId) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (n : Nat) (bor : Tag) (new : Item) (α' : Stacks)
    (pr : match new.protector with | some c => c < nxtc | none => True)
    (tg : new.tg <t nxtp) (fresh : TagFresh new.tg α l n)
    (acc : forEach α l n false (fun stk => grant stk bor new cids) = some α')
    (wf : WfStacks α nxtp nxtc) : WfStacks α' nxtp nxtc := by
  intro p stk' he
  obtain ⟨stk, hs, sub, _⟩ := forEach_grant _ _ _ _ _ _ _ acc p stk' he
  constructor
  · apply taggedSublist_stackItemIncluded _ _ _ _ sub
    intro it hi
    rcases List.mem_cons.mp hi with rfl | hin
    · exact ⟨tg, pr⟩
    · obtain ⟨lt, hp⟩ := (wf _ _ hs).1 _ hin
      exact ⟨lt, hp⟩
  · rcases forEach_lookup_case _ _ _ _ _ acc _ _ _ hs he with rfl | ⟨hf, i, lt, rfl⟩
    · exact (wf _ _ hs).2
    · refine grant_stackItemTaggedNoDup _ _ _ _ _ ?_ hf (wf _ _ hs).2
      cases e : new.tg <;> rw [e] at fresh
      · exact fresh i _ lt hs
      · trivial

@[rocq_alias simuliris.stacked_borrows.steps_wf.reborrowN_wf_stack]
theorem reborrowN_wf_stack (α : Stacks) (nxtc : CallId) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (n : Nat) (old new : Tag) (pm : Permission) (bar : Option CallId) (α' : Stacks)
    (pr : match bar with | some c => c < nxtc | none => True)
    (tg : new <t nxtp) (fresh : TagFresh new α l n)
    (rb : reborrowN α cids l n old new pm bar = some α')
    (wf : WfStacks α nxtp nxtc ∧ WfNonEmpty α) :
    dom α = dom α' ∧ WfStacks α' nxtp nxtc ∧ WfNonEmpty α' := by
  unfold reborrowN at rb
  exact ⟨forEach_dom _ _ _ _ _ rb, forEach_grant_stackItem _ _ _ _ _ _ _ ⟨pm, new, bar⟩ _
    pr tg fresh rb wf.1, forEach_grant_non_empty _ _ _ _ _ _ _ rb wf.2⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.unsafe_action_wf_stack]
theorem unsafeAction_wf_stack (f : Stacks → Loc → Nat → Bool → Option Stacks) (α : Stacks) (l : Loc)
    (last fs us : Nat) (α' : Stacks) (l' c' : Nat) (nxtp : PtrId) (nxtc : CallId)
    (P : Stacks → Loc → Nat → Prop)
    (hp : ∀ α l sz₁ sz₂, P α l (sz₁ + sz₂) →
      P α l sz₁ ∧ ∀ α' : Stacks,
        (∀ i : Nat, i < sz₂ → α'[l +ₗ sz₁ +ₗ i]? = α[l +ₗ sz₁ +ₗ i]?) → P α' (l +ₗ sz₁) sz₂)
    (hf₀ : ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?)
    (hf : ∀ α₁ α₂ l n b, P α₁ l n → f α₁ l n b = some α₂ →
      WfStacks α₁ nxtp nxtc ∧ WfNonEmpty α₁ →
      dom α₁ = dom α₂ ∧ WfStacks α₂ nxtp nxtc ∧ WfNonEmpty α₂)
    (h₀ : P α (l +ₗ last) (l' - last)) (h : unsafeAction f α l last fs us = some (α', l', c'))
    (wf : WfStacks α nxtp nxtc ∧ WfNonEmpty α) :
    dom α = dom α' ∧ WfStacks α' nxtp nxtc ∧ WfNonEmpty α' := by
  rw [unsafeAction] at h
  obtain ⟨a₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [show last + fs + us - last = fs + us by omega] at h₀
  obtain ⟨hleft, hright⟩ := hp _ _ _ _ h₀
  obtain ⟨hd₁, wf₁⟩ := hf _ _ _ _ _ hleft h₁ wf
  have hnext : P a₁ (l +ₗ last +ₗ fs) us := by
    apply hright
    intro i hi
    apply hf₀ _ _ _ _ _ h₁
    intro j hj
    rw [shiftLoc_assoc (l +ₗ last)]
    exact fun he => by have := shiftLoc_inj (l +ₗ last) he; omega
  rw [shiftLoc_assoc_nat] at hnext
  obtain ⟨hd₂, wf₂⟩ := hf _ _ _ _ _ hnext h₂ wf₁
  exact ⟨hd₁.trans hd₂, wf₂⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.unsafe_action_offsets]
theorem unsafeAction_offsets {A : Type _} (f : A → Loc → Nat → Bool → Option A) (a : A)
    (l : Loc) (last fsz usz : Nat) (a' : A) (last' cur' : Nat)
    (h : unsafeAction f a l last fsz usz = some (a', last', cur')) :
    last' = last + fsz + usz ∧ cur' = 0 := by
  rw [unsafeAction] at h
  obtain ⟨a₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.visit_freeze_sensitive'_offsets]
theorem visitFreezeSensitive'_offsets {A : Type _} (l : Loc) (f : A → Loc → Nat → Bool → Option A)
    (a : A) (last cur : Nat) (T : Ty) (a' : A) (last' cur' : Nat) :
    let HA := fun (out : Option (A × Nat × Nat)) (l₁ c₁ : Nat) (t : Ty) (a₂ : A) (l₂ c₂ : Nat) =>
      out = some (a₂, l₂, c₂) → l₁ ≤ l₂ ∧ l₂ + c₂ = l₁ + c₁ + tsize t
    HA (visitFreezeSensitive' l f a last cur T) last cur T a' last' cur' := by
  intro HA
  refine visitFreezeSensitive'.induct
    (fun x i j t => ∀ y k m, HA (visitFreezeSensitive' l f x i j t) i j t y k m)
    (fun x i j ts => ∀ y k m, HA (visitLR l f x i j ts) i j (.product ts) y k m)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a last cur T a' last' cur'
  · intro x i j n y k m h
    rw [visitFreezeSensitive'.eq_1] at h
    cases h
    rw [tsize.eq_1]
    omega
  · intro x i j pk t y k m h
    rw [visitFreezeSensitive'.eq_2] at h
    cases h
    rw [tsize.eq_2]
    omega
  · intro x i j t y k m h
    rw [visitFreezeSensitive'.eq_3] at h
    obtain ⟨rfl, rfl⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    rw [tsize.eq_3]
    omega
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr] at h
    cases h
    omega
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_4, ite_eq_right fr] at h
    obtain ⟨rfl, rfl⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    omega
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr] at h
    cases h
    omega
  · intro x i j ts fr ih y k m h
    rw [visitFreezeSensitive'.eq_5, ite_eq_right fr] at h
    exact ih _ _ _ h
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr] at h
    cases h
    omega
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_6, ite_eq_right fr] at h
    obtain ⟨rfl, rfl⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    omega
  · intro x i j y k m h
    rw [visitLR.eq_1] at h
    cases h
    simp [tsize.eq_5]
  · intro x i j t ts ih₁ ih₂ y k m h
    rw [visitLR.eq_2] at h
    obtain ⟨⟨z, p, q⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨le₁, eq₁⟩ := ih₁ _ _ _ he
    obtain ⟨le₂, eq₂⟩ := ih₂ (z, p, q) _ _ _ h
    dsimp only at le₂ eq₂
    rw [tsize_product_cons]
    omega

@[rocq_alias simuliris.stacked_borrows.steps_wf.unsafe_action_stacks_unchanged]
theorem unsafeAction_stacks_unchanged (f : Stacks → Loc → Nat → Bool → Option Stacks) (α : Stacks)
    (l : Loc) (last fsz usz : Nat) (α' : Stacks) (ln cn : Nat)
    (hf : ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?)
    (h : unsafeAction f α l last fsz usz = some (α', ln, cn)) :
    last ≤ ln ∧
    ∀ p : Loc, (∀ i : Nat, last ≤ i ∧ i < ln → p ≠ l +ₗ i) → α'[p]? = α[p]? := by
  rw [unsafeAction] at h
  obtain ⟨a₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨by omega, ?_⟩
  intro p out
  rw [hf _ _ _ _ _ h₂ p ?_, hf _ _ _ _ _ h₁ p ?_] <;>
    intro i hi <;> rw [shiftLoc_assoc, ← Int.natCast_add] <;> exact out _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_wf.visit_freeze_sensitive'_stacks_unchanged]
theorem visitFreezeSensitive'_stacks_unchanged (l : Loc) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (α α' : Stacks) (last cur : Nat) (T : Ty) (l' c' : Nat) :
    let HF := fun (f : Stacks → Loc → Nat → Bool → Option Stacks) => ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?
    let UC := fun (α₁ α₂ : Stacks) (l : Loc) (lo ln : Nat) =>
      lo ≤ ln ∧ ∀ p : Loc, (∀ i : Nat, lo ≤ i ∧ i < ln → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?
    HF f → visitFreezeSensitive' l f α last cur T = some (α', l', c') → UC α α' l last l' := by
  intro HF UC
  refine visitFreezeSensitive'.induct
    (fun x i j t => ∀ y k m, HF f → visitFreezeSensitive' l f x i j t = some (y, k, m) → UC x y l i k)
    (fun x i j ts => ∀ y k m, HF f → visitLR l f x i j ts = some (y, k, m) → UC x y l i k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ α last cur T α' l' c'
  · intro x i j n y k m hf h
    rw [visitFreezeSensitive'.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j pk t y k m hf h
    rw [visitFreezeSensitive'.eq_2] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j t y k m hf h
    rw [visitFreezeSensitive'.eq_3] at h
    exact unsafeAction_stacks_unchanged _ _ _ _ _ _ _ _ _ hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_4, ite_eq_right fr] at h
    exact unsafeAction_stacks_unchanged _ _ _ _ _ _ _ _ _ hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j ts fr ih y k m hf h
    rw [visitFreezeSensitive'.eq_5, ite_eq_right fr] at h
    exact ih _ _ _ hf h
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j ts fr y k m hf h
    rw [visitFreezeSensitive'.eq_6, ite_eq_right fr] at h
    exact unsafeAction_stacks_unchanged _ _ _ _ _ _ _ _ _ hf h
  · intro x i j y k m hf h
    rw [visitLR.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · intro x i j t ts ih₁ ih₂ y k m hf h
    rw [visitLR.eq_2] at h
    obtain ⟨⟨z, p, q⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨le₁, out₁⟩ := ih₁ _ _ _ hf he
    obtain ⟨le₂, out₂⟩ := ih₂ (z, p, q) _ _ _ hf h
    dsimp only at le₂ out₂
    refine ⟨Nat.le_trans le₁ le₂, ?_⟩
    intro u hu
    rw [out₂ u ?_, out₁ u ?_] <;> intro r hr <;> exact hu r (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_wf.visit_freeze_sensitive_stacks_unchanged]
theorem visitFreezeSensitive_stacks_unchanged (l : Loc) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (α α' : Stacks) (T : Ty)
    (hf : ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?)
    (h : visitFreezeSensitive l T f α = some α') :
    ∀ p : Loc, (∀ i : Nat, i < tsize T → p ≠ l +ₗ i) → α'[p]? = α[p]? := by
  rw [visitFreezeSensitive] at h
  split at h <;> try contradiction
  rename_i a₁ l₁ c₁ he
  obtain ⟨_, eq⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
  simp only [Nat.zero_add] at eq
  obtain ⟨_, out⟩ := visitFreezeSensitive'_stacks_unchanged _ _ _ _ _ _ _ _ _ hf he
  intro p hp
  rw [hf _ _ _ _ _ h p ?_, out p ?_]
  · exact fun i hi => hp i (by omega)
  · intro i hi
    rw [shiftLoc_assoc, ← Int.natCast_add]
    exact hp _ (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_wf.visit_freeze_sensitive'_wf_stack]
theorem visitFreezeSensitive'_wf_stack (l : Loc) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (α α' : Stacks) (last cur : Nat) (T : Ty) (l' c' : Nat) (nxtp : PtrId) (nxtc : CallId)
    (P : Stacks → Loc → Nat → Prop) :
    let Hα := fun α₁ α₂ l n => P α₁ l n → WfStacks α₁ nxtp nxtc ∧ WfNonEmpty α₁ →
      dom α₁ = dom α₂ ∧ WfStacks α₂ nxtp nxtc ∧ WfNonEmpty α₂
    let HP := ∀ α l sz₁ sz₂, P α l (sz₁ + sz₂) →
      P α l sz₁ ∧ ∀ α' : Stacks,
        (∀ i : Nat, i < sz₂ → α'[l +ₗ sz₁ +ₗ i]? = α[l +ₗ sz₁ +ₗ i]?) → P α' (l +ₗ sz₁) sz₂
    let HF₀ := fun (f : Stacks → Loc → Nat → Bool → Option Stacks) => ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?
    let HF := fun (f : Stacks → Loc → Nat → Bool → Option Stacks) =>
      ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ → Hα α₁ α₂ l n
    HP → visitFreezeSensitive' l f α last cur T = some (α', l', c') →
      last ≤ l' ∧ (HF₀ f → HF f → Hα α α' (l +ₗ last) (l' - last)) := by
  intro Hα HP HF₀ HF hp
  refine visitFreezeSensitive'.induct
    (fun x i j t => ∀ y k m, visitFreezeSensitive' l f x i j t = some (y, k, m) →
      i ≤ k ∧ (HF₀ f → HF f → Hα x y (l +ₗ i) (k - i)))
    (fun x i j ts => ∀ y k m, visitLR l f x i j ts = some (y, k, m) →
      i ≤ k ∧ (HF₀ f → HF f → Hα x y (l +ₗ i) (k - i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ α last cur T α' l' c'
  · intro x i j n y k m h
    rw [visitFreezeSensitive'.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j pk t y k m h
    rw [visitFreezeSensitive'.eq_2] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j t y k m h
    rw [visitFreezeSensitive'.eq_3] at h
    have ⟨eq, _⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    refine ⟨by omega, ?_⟩
    intro hf₀ hf hpre
    exact unsafeAction_wf_stack _ _ _ _ _ _ _ _ _ _ _ P hp hf₀
      (fun a b p n flag ha he => hf a b p n flag he ha) hpre h
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_4, ite_eq_right fr] at h
    have ⟨eq, _⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    refine ⟨by omega, ?_⟩
    intro hf₀ hf hpre
    exact unsafeAction_wf_stack _ _ _ _ _ _ _ _ _ _ _ P hp hf₀
      (fun a b p n flag ha he => hf a b p n flag he ha) hpre h
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j ts fr ih y k m h
    rw [visitFreezeSensitive'.eq_5, ite_eq_right fr] at h
    exact ih _ _ _ h
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j ts fr y k m h
    rw [visitFreezeSensitive'.eq_6, ite_eq_right fr] at h
    have ⟨eq, _⟩ := unsafeAction_offsets _ _ _ _ _ _ _ _ _ h
    refine ⟨by omega, ?_⟩
    intro hf₀ hf hpre
    exact unsafeAction_wf_stack _ _ _ _ _ _ _ _ _ _ _ P hp hf₀
      (fun a b p n flag ha he => hf a b p n flag he ha) hpre h
  · intro x i j y k m h
    rw [visitLR.eq_1] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ _ hw => ⟨rfl, hw⟩⟩
  · intro x i j t ts ih₁ ih₂ y k m h
    rw [visitLR.eq_2] at h
    obtain ⟨⟨z, p, q⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨le₁, _⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
    obtain ⟨_, wf₁⟩ := ih₁ _ _ _ he
    obtain ⟨le₂, wf₂⟩ := ih₂ (z, p, q) _ _ _ h
    dsimp only at le₂ wf₂
    refine ⟨Nat.le_trans le₁ le₂, ?_⟩
    intro hf₀ hf hpre hw
    obtain ⟨_, unc⟩ := visitFreezeSensitive'_stacks_unchanged _ _ _ _ _ _ _ _ _ hf₀ he
    obtain ⟨hleft, hright⟩ := hp x (l +ₗ i) (p-i) (k-p)
      (by rw [show p-i + (k-p) = k-i by omega]; exact hpre)
    obtain ⟨hd, hw'⟩ := wf₁ hf₀ hf hleft hw
    rw [hd]
    apply wf₂ hf₀ hf _ hw'
    rw [shiftLoc_assoc, ← Int.natCast_add, show i + (p-i) = p by omega] at hright
    apply hright
    intro r _
    apply unc
    intro s hs
    rw [shiftLoc_assoc, ← Int.natCast_add]
    exact fun eq => by have := shiftLoc_inj l eq; omega

@[rocq_alias simuliris.stacked_borrows.steps_wf.visit_freeze_sensitive_wf_stack]
theorem visitFreezeSensitive_wf_stack (l : Loc) (T : Ty) (f : Stacks → Loc → Nat → Bool → Option Stacks)
    (nxtp : PtrId) (nxtc : CallId) (α α' : Stacks) (P : Stacks → Loc → Nat → Prop) :
    let HP := ∀ α l sz₁ sz₂, P α l (sz₁ + sz₂) →
      P α l sz₁ ∧ ∀ α' : Stacks,
        (∀ i : Nat, i < sz₂ → α'[l +ₗ sz₁ +ₗ i]? = α[l +ₗ sz₁ +ₗ i]?) → P α' (l +ₗ sz₁) sz₂
    let HF₀ := fun (f : Stacks → Loc → Nat → Bool → Option Stacks) => ∀ α₁ α₂ l n b, f α₁ l n b = some α₂ →
      ∀ p : Loc, (∀ i : Nat, i < n → p ≠ l +ₗ i) → α₂[p]? = α₁[p]?
    HP → HF₀ f →
    (∀ α₁ α₂ l n b, f α₁ l n b = some α₂ → P α₁ l n →
      WfStacks α₁ nxtp nxtc ∧ WfNonEmpty α₁ →
      dom α₁ = dom α₂ ∧ WfStacks α₂ nxtp nxtc ∧ WfNonEmpty α₂) →
    visitFreezeSensitive l T f α = some α' → P α l (tsize T) →
    WfStacks α nxtp nxtc ∧ WfNonEmpty α →
    dom α = dom α' ∧ WfStacks α' nxtp nxtc ∧ WfNonEmpty α' := by
  intro HP HF₀ hp hf₀ hf h hpre hw
  rw [visitFreezeSensitive] at h
  split at h <;> try contradiction
  rename_i a₁ last cur he
  obtain ⟨_, wf'⟩ := visitFreezeSensitive'_wf_stack _ _ _ _ _ _ _ _ _ nxtp nxtc P hp he
  specialize wf' hf₀ hf
  rw [shiftLoc_zero_nat, Nat.sub_zero] at wf'
  obtain ⟨_, eq⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
  simp only [Nat.zero_add] at eq
  rw [← eq] at hpre
  obtain ⟨hleft, hright⟩ := hp _ _ _ _ hpre
  obtain ⟨hd, hw'⟩ := wf' hleft hw
  rw [hd]
  apply hf _ _ _ _ _ h _ hw'
  apply hright
  intro i _
  apply (visitFreezeSensitive'_stacks_unchanged _ _ _ _ _ _ _ _ _ hf₀ he).2
  intro j hj
  rw [shiftLoc_assoc, ← Int.natCast_add]
  exact fun e => by have := shiftLoc_inj l e; omega

@[rocq_alias simuliris.stacked_borrows.steps_wf.tag_fresh_split]
theorem tagFresh_split (α : Stacks) (l : Loc) (sz₁ sz₂ : Nat) (new : Tag)
    (fresh : TagFresh new α l (sz₁ + sz₂)) :
    TagFresh new α l sz₁ ∧ ∀ α' : Stacks,
      (∀ i : Nat, i < sz₂ → α'[l +ₗ sz₁ +ₗ i]? = α[l +ₗ sz₁ +ₗ i]?) →
        TagFresh new α' (l +ₗ sz₁) sz₂ := by
  cases new with
  | untagged => exact ⟨trivial, fun _ _ => trivial⟩
  | tagged t =>
    constructor
    · exact fun i s hi => fresh i s (by omega)
    · intro α' unc i s hi he
      rw [unc i hi, shiftLoc_assoc, ← Int.natCast_add] at he
      exact fresh _ _ (by omega) he

@[rocq_alias simuliris.stacked_borrows.steps_wf.reborrow_wf_stack]
theorem reborrow_wf_stack (α : Stacks) (nxtc : CallId) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (old : Tag) (T : Ty) (kind : RefKind) (new : Tag) (bar : Option CallId) (α' : Stacks)
    (tg : new <t nxtp) (pr : match bar with | some c => c < nxtc | none => True)
    (fresh : TagFresh new α l (tsize T)) (rb : reborrow α cids l old T kind new bar = some α')
    (wf : WfStacks α nxtp nxtc ∧ WfNonEmpty α) :
    dom α = dom α' ∧ WfStacks α' nxtp nxtc ∧ WfNonEmpty α' := by
  unfold reborrow at rb
  cases kind
  case uniqueRef two =>
    cases two
    · exact reborrowN_wf_stack α nxtc cids nxtp l (tsize T) old new .unique bar α' pr tg fresh rb wf
    · exact reborrowN_wf_stack α nxtc cids nxtp l (tsize T) old new
        .sharedReadWrite bar α' pr tg fresh rb wf
  case' rawRef m =>
    cases m
    case true =>
      exact reborrowN_wf_stack α nxtc cids nxtp l (tsize T) old new
        .sharedReadWrite bar α' pr tg fresh rb wf
  all_goals
    refine visitFreezeSensitive_wf_stack l T
      (fun a p n frozen => reborrowN a cids p n old new
        (if frozen then .sharedReadOnly else .sharedReadWrite) bar)
      nxtp nxtc α α' (TagFresh new) (fun _ _ _ _ => tagFresh_split _ _ _ _ _) ?_ ?_ rb fresh wf
    · intro a b p n flag he
      unfold reborrowN at he
      exact (forEach_lookup _ _ _ _ _ he).2.2
    · intro a b p n flag he hfr
      exact reborrowN_wf_stack _ _ _ _ _ _ _ _ _ _ _ pr tg hfr he

@[rocq_alias simuliris.stacked_borrows.steps_wf.retag_ref_wf_stack]
theorem retagRef_wf_stack (α : Stacks) (nxtc : CallId) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (old : Tag) (T : Ty) (kind : RefKind) (bar : Option CallId)
    (bor' : Tag) (α' : Stacks) (nxtp' : PtrId)
    (pr : match bar with | some c => c < nxtc | none => True)
    (h : retagRef α cids nxtp l old T kind bar = some ((bor', α'), nxtp'))
    (wf : WfStacks α nxtp nxtc) (ne : WfNonEmpty α) :
    dom α = dom α' ∧ WfStacks α' nxtp' nxtc ∧ WfNonEmpty α' := by
  unfold retagRef at h
  split at h
  · cases h
    exact ⟨rfl, wf, ne⟩
  · obtain ⟨a, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine reborrow_wf_stack _ _ _ _ _ _ _ _ _ _ _ ?_ pr ?_ hr ?_
    · cases kind <;> simp [tagIncluded]
    · cases kind
      case rawRef => trivial
      all_goals
        intro i s _ hs it hi eq
        have lt := ((wf _ _ hs).1 _ hi).1
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
    · exact ⟨wf_stackItem_mono _ (Nat.le_succ _) (Nat.le_refl _) wf, ne⟩

@[rocq_alias simuliris.stacked_borrows.steps_wf.borrow_barrier_Some]
def borrowBarrierSome (nxtc : CallId) (kind : RetagKind) (c : CallId) : Prop :=
  match kind with | .fnEntry => c < nxtc | _ => True

@[rocq_alias simuliris.stacked_borrows.steps_wf.retag_wf]
theorem retag_wf (h : Mem) (α : Stacks) (nxtp : PtrId) (nxtc c : CallId) (cids : CallIdSet)
    (l : Loc) (otag : Tag) (rkind : RetagKind) (pk : PointerKind) (T : Ty)
    (ntag : Tag) (α' : Stacks) (nxtp' : PtrId) (hc : c ∈ cids)
    (rt : retag α nxtp cids c l otag rkind pk T = some ((ntag, α'), nxtp'))
    (wf : StateWf ⟨h, α, cids, nxtp, nxtc⟩) : StateWf ⟨h, α', cids, nxtp', nxtc⟩ := by
  have bound : borrowBarrierSome nxtc rkind c := by
    cases rkind <;> first | trivial | exact wf.cidAgree _ hc
  have viaRef (kind : RefKind) (bar : Option CallId)
      (pr : match bar with | some c => c < nxtc | none => True)
      (hr : retagRef α cids nxtp l otag T kind bar = some ((ntag, α'), nxtp')) :
      StateWf ⟨h, α', cids, nxtp', nxtc⟩ := by
    obtain ⟨hd, hw, ne⟩ := retagRef_wf_stack _ _ _ _ _ _ _ _ _ _ _ _ pr hr wf.stackItem wf.nonEmpty
    exact ⟨wf.dom.trans hd, hw, ne, wf.cidAgree⟩
  cases pk with
  | refPtr m =>
    have hb : match addingProtector rkind c with | some c' => c' < nxtc | none => True := by
      cases rkind <;> exact bound
    cases m
    · exact viaRef (.uniqueRef (isTwoPhase rkind)) _ hb rt
    · exact viaRef .sharedRef _ hb rt
  | rawPtr m =>
    cases m <;> cases rkind
    all_goals first | (cases rt; exact wf) | exact viaRef (.rawRef true) none trivial rt
                    | exact viaRef (.rawRef false) none trivial rt
  | boxPtr => exact viaRef (.uniqueRef false) none trivial rt

@[rocq_alias simuliris.stacked_borrows.steps_wf.retag_step_wf]
theorem retag_step_wf (σ σ' : State) (e e' : Expr) (l : Loc) (ot nt : Tag) (pk : PointerKind)
    (T : Ty) (kind : RetagKind) (c : CallId)
    (efs : List Expr) (bs : MemExprStep σ.shp e (.retag l ot nt pk T kind c) σ'.shp e' efs)
    (ins : BorStep σ.sst σ.scs σ.snp σ.snc (.retag l ot nt pk T kind c)
      σ'.sst σ'.scs σ'.snp σ'.snc) (wf : StateWf σ) : StateWf σ' := by
  cases σ with | mk h α cids nxtp nxtc =>
  cases σ' with | mk h' α' cids' nxtp' nxtc' =>
  dsimp only at bs ins
  cases bs
  cases ins with | retag _ _ _ _ _ _ _ _ _ hc rt =>
  exact retag_wf _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc rt wf

@[rocq_alias simuliris.stacked_borrows.steps_wf.base_step_wf]
theorem base_step_wf (P : Prog) (σ σ' : State) (e e' : Expr) (efs : List Expr)
    (hs : BaseStep P e σ e' σ' efs) (wf : StateWf σ) : StateWf σ' := by
  cases hs with
  | headPure => exact wf
  | headImpure _ _ _ ev h' α' cids' p' c' _ bs ins =>
    cases ev with
    | alloc => exact alloc_step_wf σ _ _ _ _ _ _ _ bs ins wf
    | dealloc => exact dealloc_step_wf σ _ _ _ _ _ _ _ bs ins wf
    | copy => exact copy_step_wf σ _ _ _ _ _ _ _ _ bs ins wf
    | failedCopy => exact failedCopy_step_wf σ _ _ _ _ _ _ _ bs ins wf
    | write => exact write_step_wf σ _ _ _ _ _ _ _ _ bs ins wf
    | initCall => exact initCall_step_wf σ _ _ _ _ _ bs ins wf
    | endCall => exact endCall_step_wf σ _ _ _ _ _ bs ins wf
    | retag => exact retag_step_wf σ _ _ _ _ _ _ _ _ _ _ _ bs ins wf
    | silent => cases bs

end Simuliris.StackedBorrows
