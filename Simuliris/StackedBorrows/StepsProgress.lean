/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_progress.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.StepsWf

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Progress under explicit memory and permission hypotheses. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang Stdpp GMap

@[rocq_alias simuliris.stacked_borrows.steps_progress.alloc_base_step]
theorem alloc_base_step (P : Prog) (σ : State) (T : Ty) :
    let l : Loc := (freshBlock σ.shp, 0)
    let t := σ.snp
    let σ' : State := ⟨initMem l (tsize T) σ.shp, initStacks σ.sst l (tsize T) (.tagged t),
      σ.scs, t.succ, σ.snc⟩
    BaseStep P (.alloc T) σ (.place l (.tagged t) T) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.alloc _ _) (.alloc _ _)

@[rocq_alias simuliris.stacked_borrows.steps_progress.find_granting_is_Some]
theorem findGranting_is_Some (stk : Stack) (kind : AccessKind) (bor : Tag)
    (h : ∃ it ∈ stk, it.tg = bor ∧ it.perm ≠ .disabled ∧
      (kind = .write → it.perm ≠ .sharedReadOnly)) : (findGranting stk kind bor).isSome := by
  obtain ⟨it, hi, eq, nd, kd⟩ := h
  have hg : matchedGrant kind bor it := by
    refine ⟨?_, eq⟩
    cases e : it.perm <;> cases kind <;> simp_all [grants]
  obtain ⟨p, he⟩ := Option.isSome_iff_exists.mp (list_find_elem_of (matchedGrant kind bor) _ _ hi hg)
  rw [findGranting, he]
  rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.dealloc1_progress]
theorem dealloc1_progress (stk : Stack) (bor : Tag) (cids : CallIdSet)
    (pr : ∀ it ∈ stk, ¬ isActiveProtector cids it)
    (h : ∃ it ∈ stk, it.tg = bor ∧ it.perm ≠ .disabled ∧ it.perm ≠ .sharedReadOnly) :
    (dealloc1 stk bor cids).isSome := by
  obtain ⟨it, hi, ht, hd, hr⟩ := h
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (findGranting_is_Some stk .write bor
    ⟨it, hi, ht, hd, fun _ => hr⟩)
  rw [dealloc1, hg, findTopActiveProtector, list_find_none_inv _ _ pr]
  rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.for_each_is_Some]
theorem forEach_is_Some (α : Stacks) (l : Loc) (n : Nat) (b : Bool) (f : Stack → Option Stack)
    (inside : ∀ m : Int, 0 ≤ m ∧ m < n → l +ₗ m ∈ dom α)
    (hf : ∀ (m : Nat) stk, m < n → α[l +ₗ m]? = some stk → (f stk).isSome) :
    (forEach α l n b f).isSome := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s, he⟩ := Option.isSome_iff_exists.mp (mem_dom.mp (inside n (by omega)))
    obtain ⟨s', he'⟩ := Option.isSome_iff_exists.mp (hf n s (by omega) he)
    rw [forEach, he]
    simp only [Option.bind_eq_bind, Option.bind_some, he']
    cases b
    · apply ih
      · intro m hm
        rw [mem_dom, lookup_insert_ne]
        · exact mem_dom.mp (inside _ (by omega))
        · exact fun eq => by have := shiftLoc_inj l eq; omega
      · intro m stk hm
        rw [lookup_insert_ne]
        · exact hf _ _ (by omega)
        · exact fun eq => by have := shiftLoc_inj l eq; omega
    · apply ih
      · intro m hm
        rw [mem_dom, lookup_erase_ne]
        · exact mem_dom.mp (inside _ (by omega))
        · exact fun eq => by have := shiftLoc_inj l eq; omega
      · intro m stk hm
        rw [lookup_erase_ne]
        · exact hf _ _ (by omega)
        · exact fun eq => by have := shiftLoc_inj l eq; omega

@[rocq_alias simuliris.stacked_borrows.steps_progress.item_inactive_protector]
def ItemInactiveProtector (cids : CallIdSet) (it : Item) :=
  match it.protector with | some c => ¬ isActive cids c | none => True

@[rocq_alias simuliris.stacked_borrows.steps_progress.memory_deallocated_progress]
theorem memoryDeallocated_progress (α : Stacks) (cids : CallIdSet) (l : Loc) (bor : Tag) (n : Nat)
    (inside : ∀ m : Int, 0 ≤ m ∧ m < n → l +ₗ m ∈ dom α)
    (items : ∀ (m : Nat) stk, m < n → α[l +ₗ m]? = some stk →
      (∃ it ∈ stk, it.tg = bor ∧ it.perm ≠ .disabled ∧ it.perm ≠ .sharedReadOnly) ∧
        ∀ it ∈ stk, ItemInactiveProtector cids it) :
    (memoryDeallocated α cids l bor n).isSome := by
  unfold memoryDeallocated
  apply forEach_is_Some _ _ _ _ _ inside
  intro m stk lt he
  obtain ⟨hi, pr⟩ := items m stk lt he
  have inactive : ∀ it ∈ stk, ¬ isActiveProtector cids it := by
    intro it h
    specialize pr it h
    unfold ItemInactiveProtector at pr
    unfold isActiveProtector
    cases e : it.protector <;> rw [e] at pr
    · exact id
    · exact fun hx => pr hx.1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (dealloc1_progress stk bor cids inactive hi)
  rw [hu]
  rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.dealloc_base_step']
theorem dealloc_base_step' (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty) (α : Stacks)
    (_wf : StateWf σ)
    (hd : ∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < (tsize T : Int))
    (md : memoryDeallocated σ.sst σ.scs l bor (tsize T) = some α) :
    let σ' : State := ⟨freeMem l (tsize T) σ.shp, α, σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.free (.place l bor T)) σ sb(#[☠]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.dealloc _ _ _ hd) (.dealloc _ _ _ _ md)

@[rocq_alias simuliris.stacked_borrows.steps_progress.dealloc_base_step]
theorem dealloc_base_step (P : Prog) (σ : State) (T : Ty) (l : Loc) (bor : Tag)
    (wf : StateWf σ) (blk : ∀ m : Int, l +ₗ m ∈ dom σ.shp ↔ 0 ≤ m ∧ m < (tsize T : Int))
    (items : ∀ (n : Nat) stk, n < tsize T → σ.sst[l +ₗ n]? = some stk →
      (∃ it ∈ stk, it.tg = bor ∧ it.perm ≠ .disabled ∧ it.perm ≠ .sharedReadOnly) ∧
        ∀ it ∈ stk, ItemInactiveProtector σ.scs it) :
    ∃ σ', BaseStep P (.free (.place l bor T)) σ sb(#[☠]) σ' [] := by
  obtain ⟨α', md⟩ := Option.isSome_iff_exists.mp (memoryDeallocated_progress _ _ _ _ _
    (fun m hm => by rw [← wf.dom]; exact (blk m).mpr hm) items)
  exact ⟨_, .headImpure σ _ _ _ _ _ _ _ _ _
    (.dealloc _ _ _ (fun m => mem_dom.symm.trans (blk m))) (.dealloc α' _ _ _ md)⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.read_mem_is_Some']
theorem readMem_is_Some' (l : Loc) (n : Nat) (h : Mem) :
    (∀ m : Nat, m < n → l +ₗ m ∈ dom h) ↔ (readMem l n h).isSome := by
  have aux (x : Loc) (k : Nat) (oacc : Option Value) (ha : oacc.isSome) :
      (∀ m : Nat, m < k → x +ₗ m ∈ dom h) ↔ (readMem.go h x k oacc).isSome := by
    induction x, k, oacc using readMem.go.induct with
    | case1 x oacc => exact ⟨fun _ => ha, fun _ _ hm => by omega⟩
    | case2 x k oacc ih =>
      obtain ⟨acc, rfl⟩ := Option.isSome_iff_exists.mp ha
      rw [readMem.go]
      simp only [Option.bind_eq_bind, Option.bind_some]
      constructor
      · intro blk
        obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp (mem_dom.mp
          (show x ∈ dom h by simpa only [shiftLoc_zero_nat] using blk 0 (by omega)))
        rw [he, Option.bind_some]
        apply (ih acc v rfl).mp
        intro i hi
        rw [shiftLoc_assoc]
        simpa only [Int.natCast_add, Int.natCast_one] using blk (1+i) (by omega)
      · intro hr
        cases he : h[x]? with
        | none => rw [he] at hr; contradiction
        | some v =>
          rw [he, Option.bind_some] at hr
          intro i hi
          cases i with
          | zero => rw [shiftLoc_zero_nat, mem_dom, he]; rfl
          | succ i =>
            rw [show x +ₗ i.succ = x +ₗ 1 +ₗ i by rw [shiftLoc_assoc]; congr 1; omega]
            exact (ih acc v rfl).mpr hr i (by omega)
  exact aux l n (some []) rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.read_mem_is_Some]
theorem readMem_is_Some (l : Loc) (n : Nat) (h : Mem)
    (blk : ∀ m : Nat, m < n → l +ₗ m ∈ dom h) : (readMem l n h).isSome :=
  (readMem_is_Some' l n h).mp blk

@[rocq_alias simuliris.stacked_borrows.steps_progress.read_mem_values]
theorem readMem_values (l : Loc) (n : Nat) (h : Mem) (v : Value)
    (hr : readMem l n h = some v) :
    v.length = n ∧ ∀ i : Nat, i < n → h[l +ₗ i]? = v[i]? := by
  have aux (x : Loc) (k : Nat) (oacc : Option Value) (acc vl : Value) (ha : oacc = some acc)
      (he : readMem.go h x k oacc = some vl)
      (old : ∀ i : Nat, i < acc.length → h[x +ₗ ((i : Int) - acc.length)]? = acc[i]?) :
      vl.length = acc.length + k ∧
      (∀ i : Nat, i < acc.length → h[x +ₗ ((i : Int) - acc.length)]? = vl[i]?) ∧
      ∀ i : Nat, i < k → h[x +ₗ i]? = vl[acc.length + i]? := by
    induction x, k, oacc using readMem.go.induct generalizing acc vl with
    | case1 x oacc =>
      subst oacc
      cases he
      exact ⟨rfl, old, fun _ hi => by omega⟩
    | case2 x k oacc ih =>
      subst oacc
      rw [readMem.go] at he
      simp only [Option.bind_eq_bind, Option.bind_some] at he
      obtain ⟨w, hw, he⟩ := Option.bind_eq_some_iff.mp he
      have prior : ∀ i : Nat, i < (acc ++ [w]).length →
          h[x +ₗ 1 +ₗ ((i : Int) - (acc ++ [w]).length)]? = (acc ++ [w])[i]? := by
        simp only [List.length_append, List.length_singleton]
        intro i hi
        rw [shiftLoc_assoc, show 1 + ((i : Int) - (acc.length + 1 : Nat)) = i - (acc.length : Int)
          by omega]
        by_cases eq : i = acc.length
        · subst i
          rw [Int.sub_self, shiftLoc_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          exact hw
        · rw [old _ (by omega), List.getElem?_append_left (by omega)]
      obtain ⟨hlen, first, rest⟩ := ih acc w (acc ++ [w]) vl rfl he prior
      simp only [List.length_append, List.length_singleton] at hlen first rest
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        rw [← first i (by omega), shiftLoc_assoc]
        congr 2
        omega
      · intro i hi
        cases i with
        | zero =>
          rw [Nat.add_zero, ← first _ (by omega), shiftLoc_assoc]
          congr 2
          omega
        | succ i =>
          rw [show x +ₗ i.succ = x +ₗ 1 +ₗ i by rw [shiftLoc_assoc]; congr 1; omega,
            rest i (by omega), show acc.length + 1 + i = acc.length + i.succ by omega]
  obtain ⟨len, _, eq⟩ := aux l n (some []) [] v rfl hr (fun _ hi => by simp at hi)
  simpa only [List.length_nil, Nat.zero_add] using And.intro len eq

@[rocq_alias simuliris.stacked_borrows.steps_progress.read_mem_values']
theorem readMem_values' (l : Loc) (n : Nat) (h : Mem) (v : Value)
    (len : v.length = n) (look : ∀ i : Nat, i < n → h[l +ₗ i]? = v[i]?) :
    readMem l n h = some v := by
  subst n
  have blk : ∀ m : Nat, m < v.length → l +ₗ m ∈ dom h := by
    intro i hi
    rw [mem_dom, look i hi, List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (readMem_is_Some _ _ _ blk)
  suffices v' = v by rw [hv', this]
  obtain ⟨hlen, hv⟩ := readMem_values _ _ _ _ hv'
  apply List.ext_getElem hlen
  intro i hi hi'
  have he := (hv i hi').symm.trans (look i hi')
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at he
  exact Option.some.inj he

@[rocq_alias simuliris.stacked_borrows.steps_progress.replace_check'_is_Some]
theorem replaceCheck'_is_Some (cids : CallIdSet) (acc stk : Stack)
    (pr : ∀ it ∈ stk, it.perm = .unique → ItemInactiveProtector cids it) :
    (replaceCheck' cids acc stk).isSome := by
  induction stk generalizing acc with
  | nil => rfl
  | cons si stk ih =>
    rw [replaceCheck']
    split
    · rename_i hu
      have ia := pr si List.mem_cons_self hu
      have hc : checkProtector cids si := by
        unfold ItemInactiveProtector at ia
        unfold checkProtector
        cases e : si.protector <;> rw [e] at ia
        dsimp only at ia ⊢
        rw [ite_eq_right ia]
      rw [ite_eq_left hc]
      exact ih _ (fun _ hi => pr _ (List.mem_cons_of_mem _ hi))
    · exact ih _ (fun _ hi => pr _ (List.mem_cons_of_mem _ hi))

@[rocq_alias simuliris.stacked_borrows.steps_progress.replace_check_is_Some]
theorem replaceCheck_is_Some (cids : CallIdSet) (stk : Stack)
    (pr : ∀ it ∈ stk, it.perm = .unique → ItemInactiveProtector cids it) :
    (replaceCheck cids stk).isSome :=
  replaceCheck'_is_Some cids [] stk pr

@[rocq_alias simuliris.stacked_borrows.steps_progress.find_first_write_incompatible_is_Some]
theorem findFirstWriteIncompatible_is_Some (stk : Stack) (pm : Permission)
    (nd : pm ≠ .disabled) (nr : pm ≠ .sharedReadOnly) :
    (findFirstWriteIncompatible stk pm).isSome := by
  cases pm
  · rfl
  · rw [findFirstWriteIncompatible]
    split <;> rfl
  · contradiction
  · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_progress.find_first_write_incompatible_length]
theorem findFirstWriteIncompatible_length (stk : Stack) (pm : Permission) (idx : Nat)
    (h : findFirstWriteIncompatible stk pm = some idx) : idx ≤ stk.length := by
  cases pm
  · cases h; exact Nat.le_refl _
  · rw [findFirstWriteIncompatible] at h
    split at h <;> cases h <;> omega
  · contradiction
  · contradiction

@[rocq_alias simuliris.stacked_borrows.steps_progress.remove_check_is_Some]
theorem removeCheck_is_Some (cids : CallIdSet) (stk : Stack) (idx : Nat)
    (le : idx ≤ stk.length)
    (pr : ∀ i it, i < idx → stk[i]? = some it → ItemInactiveProtector cids it) :
    (removeCheck cids stk idx).isSome := by
  induction stk generalizing idx with
  | nil => cases idx with
    | zero => rfl
    | succ => simp at le
  | cons si stk ih =>
    cases idx with
    | zero => rfl
    | succ idx =>
      have ia := pr 0 si (by omega) rfl
      have hc : checkProtector cids si := by
        unfold ItemInactiveProtector at ia
        unfold checkProtector
        cases e : si.protector <;> rw [e] at ia
        dsimp only at ia ⊢
        rw [ite_eq_right ia]
      rw [removeCheck, ite_eq_left hc]
      exact ih _ (Nat.le_of_succ_le_succ le) (fun i it hi => pr i.succ it (by omega))

@[rocq_alias simuliris.stacked_borrows.steps_progress.grants_read_all]
theorem grants_read_all (pm : Permission) (nd : pm ≠ .disabled) : grants pm .read := by
  cases pm <;> first | rfl | contradiction

@[rocq_alias simuliris.stacked_borrows.steps_progress.grants_write_all]
theorem grants_write_all (pm : Permission) (nd : pm ≠ .disabled) (nr : pm ≠ .sharedReadOnly) :
    grants pm .write := by
  cases pm <;> first | rfl | contradiction

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_read_pre]
def Access1ReadPre (cids : CallIdSet) (stk : Stack) (bor : Tag) :=
  ∃ i : Nat, ∃ it : Item, stk[i]? = some it ∧ it.tg = bor ∧ it.perm ≠ .disabled ∧
    ∀ (j : Nat) jt, j < i → stk[j]? = some jt →
      (jt.perm = .disabled ∨ jt.tg ≠ bor) ∧
      match jt.perm with | .unique => ItemInactiveProtector cids jt | _ => True

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_write_pre]
def Access1WritePre (cids : CallIdSet) (stk : Stack) (bor : Tag) :=
  ∃ i : Nat, ∃ it : Item, stk[i]? = some it ∧ it.perm ≠ .disabled ∧ it.perm ≠ .sharedReadOnly ∧ it.tg = bor ∧
    ∀ (j : Nat) jt, j < i → stk[j]? = some jt →
      (jt.perm = .disabled ∨ jt.perm = .sharedReadOnly ∨ jt.tg ≠ bor) ∧
      match findFirstWriteIncompatible (stk.take i) it.perm with
      | some idx => if j < idx then ItemInactiveProtector cids jt else True
      | none => True

@[rocq_alias simuliris.stacked_borrows.steps_progress.is_write]
def isWrite : AccessKind → Bool
  | .write => true
  | .read => false

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_pre]
def Access1Pre (cids : CallIdSet) (stk : Stack) (access : AccessKind) (bor : Tag) :=
  ∃ i : Nat, ∃ it : Item, stk[i]? = some it ∧ it.perm ≠ .disabled ∧
    (isWrite access → it.perm ≠ .sharedReadOnly) ∧ it.tg = bor ∧
    ∀ (j : Nat) jt, j < i → stk[j]? = some jt →
      (jt.perm = .disabled ∨
        (if isWrite access then jt.perm = .sharedReadOnly ∨ jt.tg ≠ bor else jt.tg ≠ bor)) ∧
      if isWrite access then
        match findFirstWriteIncompatible (stk.take i) it.perm with
        | some idx => if j < idx then ItemInactiveProtector cids jt else True
        | none => True
      else
        match jt.perm with | .unique => ItemInactiveProtector cids jt | _ => True

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_is_Some]
theorem access1_is_Some (cids : CallIdSet) (stk : Stack) (kind : AccessKind) (bor : Tag)
    (pre : Access1Pre cids stk kind bor) : (access1 stk kind bor cids).isSome := by
  obtain ⟨i, it, hi, nd, iw, ht, earlier⟩ := pre
  have hf : listFind (matchedGrant kind bor) stk = some (i, it) := by
    apply (list_find_some_not_earlier _ _ _ _).mpr
    refine ⟨hi, ⟨?_, ht⟩, ?_⟩
    · cases kind
      · exact grants_read_all _ nd
      · exact grants_write_all _ nd (iw rfl)
    · intro j jt lt he gr
      rcases (earlier _ _ lt he).1 with hd | hn
      · have hg := gr.1
        rw [hd, grants] at hg
        contradiction
      · cases kind
        · exact hn gr.2
        · change jt.perm = .sharedReadOnly ∨ jt.tg ≠ bor at hn
          rcases hn with hr | hne
          · have hg := gr.1
            rw [hr, grants] at hg
            contradiction
          · exact hne gr.2
  rw [access1, findGranting, hf]
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  have le : i ≤ stk.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi).choose
  cases kind with
  | read =>
    have pr : ∀ jt ∈ stk.take i, jt.perm = .unique → ItemInactiveProtector cids jt := by
      intro jt hj hu
      obtain ⟨j, he⟩ := List.getElem?_of_mem hj
      have lt := (List.getElem?_eq_some_iff.mp he).choose
      rw [List.length_take_of_le le] at lt
      rw [List.getElem?_take_of_lt lt] at he
      have ok := (earlier _ _ lt he).2
      simpa [isWrite, hu] using ok
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (replaceCheck_is_Some _ _ pr)
    rw [hs]
    rfl
  | write =>
    obtain ⟨idx, hx⟩ := Option.isSome_iff_exists.mp
      (findFirstWriteIncompatible_is_Some (stk.take i) it.perm nd (iw rfl))
    have pr : ∀ j jt, j < idx → (stk.take i)[j]? = some jt → ItemInactiveProtector cids jt := by
      intro j jt lt he
      have lj := (List.getElem?_eq_some_iff.mp he).choose
      rw [List.length_take_of_le le] at lj
      rw [List.getElem?_take_of_lt lj] at he
      have ok := (earlier _ _ lj he).2
      simpa [isWrite, hx, lt] using ok
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
      (removeCheck_is_Some _ _ _ (findFirstWriteIncompatible_length _ _ _ hx) pr)
    rw [hx, Option.bind_some, hs]
    rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_read_is_Some]
theorem access1_read_is_Some (cids : CallIdSet) (stk : Stack) (bor : Tag)
    (pre : Access1ReadPre cids stk bor) : (access1 stk .read bor cids).isSome := by
  obtain ⟨i, it, he, ht, nd, earlier⟩ := pre
  apply access1_is_Some
  refine ⟨i, it, he, nd, by simp [isWrite], ht, ?_⟩
  intro j jt lt hj
  exact earlier _ _ lt hj

@[rocq_alias simuliris.stacked_borrows.steps_progress.memory_read_is_Some]
theorem memoryRead_is_Some (α : Stacks) (cids : CallIdSet) (l : Loc) (bor : Tag) (n : Nat)
    (inside : ∀ m : Nat, m < n → l +ₗ m ∈ dom α)
    (pre : ∀ (m : Nat) stk, m < n → α[l +ₗ m]? = some stk → Access1ReadPre cids stk bor) :
    (memoryRead α cids l bor n).isSome := by
  unfold memoryRead
  apply forEach_is_Some
  · intro m hm
    rw [← Int.toNat_of_nonneg hm.1]
    exact inside _ (by omega)
  · intro m stk lt he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (access1_read_is_Some _ _ _ (pre _ _ lt he))
    rw [hs]
    rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.copy_base_step']
theorem copy_base_step' (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty) (v : Value)
    (α : Stacks) (_wf : StateWf σ) (rm : readMem l (tsize T) σ.shp = some v)
    (mr : memoryRead σ.sst σ.scs l bor (tsize T) = some α) :
    let σ' : State := ⟨σ.shp, α, σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.copy (.place l bor T)) σ (.val v) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ rm) (.copy _ _ _ _ _ mr)

@[rocq_alias simuliris.stacked_borrows.steps_progress.copy_base_step]
theorem copy_base_step (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty)
    (wf : StateWf σ) (blk : ∀ n : Nat, n < tsize T → l +ₗ n ∈ dom σ.shp)
    (pre : ∀ (m : Nat) stk, m < tsize T → σ.sst[l +ₗ m]? = some stk →
      Access1ReadPre σ.scs stk bor) :
    ∃ v α, readMem l (tsize T) σ.shp = some v ∧
      memoryRead σ.sst σ.scs l bor (tsize T) = some α ∧
      let σ' : State := ⟨σ.shp, α, σ.scs, σ.snp, σ.snc⟩
      BaseStep P (.copy (.place l bor T)) σ (.val v) σ' [] := by
  obtain ⟨v, rm⟩ := Option.isSome_iff_exists.mp (readMem_is_Some _ _ _ blk)
  obtain ⟨α, mr⟩ := Option.isSome_iff_exists.mp (memoryRead_is_Some _ _ _ _ _
    (fun m hm => by rw [← wf.dom]; exact blk _ hm) pre)
  exact ⟨v, α, rm, mr, copy_base_step' _ _ _ _ _ _ _ wf rm mr⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.failed_copy_base_step']
theorem failedCopy_base_step' (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty)
    (_wf : StateWf σ) (mr : memoryRead σ.sst σ.scs l bor (tsize T) = none) :
    BaseStep P (.copy (.place l bor T)) σ (.val (List.replicate (tsize T) .poison)) σ [] := by
  cases σ
  exact .headImpure _ _ _ _ _ _ _ _ _ _ (.failedCopy _ _ _) (.copyFail _ _ _ mr)

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_write_is_Some]
theorem access1_write_is_Some (cids : CallIdSet) (stk : Stack) (bor : Tag)
    (pre : Access1WritePre cids stk bor) : (access1 stk .write bor cids).isSome := by
  obtain ⟨i, it, he, nd, nr, ht, earlier⟩ := pre
  apply access1_is_Some
  refine ⟨i, it, he, nd, fun _ => nr, ht, ?_⟩
  intro j jt lt hj
  exact earlier _ _ lt hj

@[rocq_alias simuliris.stacked_borrows.steps_progress.memory_written_is_Some]
theorem memoryWritten_is_Some (α : Stacks) (cids : CallIdSet) (l : Loc) (bor : Tag) (n : Nat)
    (inside : ∀ m : Nat, m < n → l +ₗ m ∈ dom α)
    (pre : ∀ (m : Nat) stk, m < n → α[l +ₗ m]? = some stk → Access1WritePre cids stk bor) :
    (memoryWritten α cids l bor n).isSome := by
  unfold memoryWritten
  apply forEach_is_Some
  · intro m hm
    rw [← Int.toNat_of_nonneg hm.1]
    exact inside _ (by omega)
  · intro m stk lt he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (access1_write_is_Some _ _ _ (pre _ _ lt he))
    rw [hs]
    rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.write_base_step']
theorem write_base_step' (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty) (v : Value)
    (α : Stacks) (len : v.length = tsize T)
    (blk : ∀ n : Nat, n < tsize T → l +ₗ n ∈ dom σ.shp)
    (mw : memoryWritten σ.sst σ.scs l bor (tsize T) = some α) :
    let σ' : State := ⟨writeMem l v σ.shp, α, σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.write (.place l bor T) (.val v)) σ sb(#[☠]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ len (by rw [len]; exact blk))
    (.write _ _ _ _ _ mw)

@[rocq_alias simuliris.stacked_borrows.steps_progress.write_base_step]
theorem write_base_step (P : Prog) (σ : State) (l : Loc) (bor : Tag) (T : Ty) (v : Value)
    (wf : StateWf σ) (len : v.length = tsize T)
    (blk : ∀ n : Nat, n < tsize T → l +ₗ n ∈ dom σ.shp)
    (pre : ∀ (m : Nat) stk, m < tsize T → σ.sst[l +ₗ m]? = some stk →
      Access1WritePre σ.scs stk bor) :
    ∃ α, memoryWritten σ.sst σ.scs l bor (tsize T) = some α ∧
      let σ' : State := ⟨writeMem l v σ.shp, α, σ.scs, σ.snp, σ.snc⟩
      BaseStep P (.write (.place l bor T) (.val v)) σ sb(#[☠]) σ' [] := by
  obtain ⟨α, mw⟩ := Option.isSome_iff_exists.mp (memoryWritten_is_Some _ _ _ _ _
    (fun m hm => by rw [← wf.dom]; exact blk _ hm) pre)
  exact ⟨α, mw, write_base_step' _ _ _ _ _ _ _ len blk mw⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.call_base_step]
theorem call_base_step (P : Prog) (σ : State) (name : FName) (e : Expr) (r : Result) (fn : Func)
    (he : P[name]? = some fn) (hr : toResult e = some r) :
    BaseStep P (.call sb(#[.fnPtr name]) e) σ (applyFunc fn r) σ [] :=
  .headPure σ _ _ _ (.call _ _ _ _ he hr)

@[rocq_alias simuliris.stacked_borrows.steps_progress.init_call_base_step]
theorem initCall_base_step (P : Prog) (σ : State) :
    let c := σ.snc
    let σ' : State := ⟨σ.shp, σ.sst, {c} ∪ σ.scs, σ.snp, c.succ⟩
    BaseStep P .initCall σ sb(#[.callId σ.snc]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.initCall _) .initCall

@[rocq_alias simuliris.stacked_borrows.steps_progress.end_call_base_step]
theorem endCall_base_step (P : Prog) (σ : State) (c : CallId) (hc : c ∈ σ.scs) :
    let σ' : State := ⟨σ.shp, σ.sst, σ.scs \ {c}, σ.snp, σ.snc⟩
    BaseStep P (.endCall sb(#[.callId c])) σ sb(#[☠]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.endCall _ _ rfl) (.endCall _ hc)

@[rocq_alias simuliris.stacked_borrows.steps_progress.unsafe_action_is_Some_weak]
theorem unsafeAction_is_Some_weak {A : Type _} (GI : A → Nat → Prop)
    (f : A → Loc → Nat → Bool → Option A) (a : A) (l : Loc) (last cur n : Nat)
    (hf : ∀ a (i j : Nat) b, (last ≤ i ∧ i ≤ j) ∧ j ≤ last + cur + n → GI a i →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ GI a' j)
    (hi : GI a last) :
    ∃ a' last' cur', unsafeAction f a l last cur n = some (a', last', cur') ∧ GI a' last' := by
  rw [unsafeAction]
  obtain ⟨a₁, he₁, hi₁⟩ := hf a last (last + cur) true (by omega) hi
  rw [show (((last + cur : Nat) : Int) - last).toNat = cur by omega] at he₁
  rw [he₁]
  simp only [Option.bind_eq_bind, Option.bind_some]
  obtain ⟨a₂, he₂, hi₂⟩ := hf a₁ (last + cur) (last + cur + n) false (by omega) hi₁
  rw [show (((last + cur + n : Nat) : Int) - (last + cur : Nat)).toNat = n by omega] at he₂
  rw [he₂]
  exact ⟨_, _, _, rfl, hi₂⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive'_is_Some]
theorem visitFreezeSensitive'_is_Some {A : Type _} (GI : A → Nat → Prop)
    (l : Loc) (f : A → Loc → Nat → Bool → Option A) (a : A) (last cur : Nat) (T : Ty)
    (hf : ∀ a (i j : Nat) b, (last ≤ i ∧ i ≤ j) ∧ j ≤ last + cur + tsize T → GI a i →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ GI a' j)
    (hi : GI a last) :
    ∃ a' last' cur', visitFreezeSensitive' l f a last cur T = some (a', last', cur') ∧ GI a' last' := by
  let step := fun last cur T => ∀ a (i j : Nat) b, (last ≤ i ∧ i ≤ j) ∧ j ≤ last + cur + tsize T → GI a i →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ GI a' j
  revert hf hi
  refine visitFreezeSensitive'.induct
    (fun x i j t => step i j t → GI x i → ∃ y k m,
      visitFreezeSensitive' l f x i j t = some (y, k, m) ∧ GI y k)
    (fun x i j ts => step i j (.product ts) → GI x i → ∃ y k m,
      visitLR l f x i j ts = some (y, k, m) ∧ GI y k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a last cur T
  · intro x i j n hf hi
    rw [visitFreezeSensitive'.eq_1]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j pk t hf hi
    rw [visitFreezeSensitive'.eq_2]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j t hf hi
    rw [visitFreezeSensitive'.eq_3]
    apply unsafeAction_is_Some_weak GI _ _ _ _ _ _ _ hi
    unfold step at hf
    rwa [tsize.eq_3] at hf
  · intro x i j ts fr hf hi
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j ts fr hf hi
    rw [visitFreezeSensitive'.eq_4, ite_eq_right fr]
    apply unsafeAction_is_Some_weak GI _ _ _ _ _ _ _ hi
    exact hf
  · intro x i j ts fr hf hi
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j ts fr ih hf hi
    rw [visitFreezeSensitive'.eq_5, ite_eq_right fr]
    exact ih hf hi
  · intro x i j ts fr hf hi
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j ts fr hf hi
    rw [visitFreezeSensitive'.eq_6, ite_eq_right fr]
    apply unsafeAction_is_Some_weak GI _ _ _ _ _ _ _ hi
    exact hf
  · intro x i j hf hi
    rw [visitLR.eq_1]
    exact ⟨_, _, _, rfl, hi⟩
  · intro x i j t ts ih₁ ih₂ hf hi
    unfold step at hf
    rw [tsize_product_cons] at hf
    obtain ⟨z, p, q, he, hz⟩ := ih₁
      (fun a m n b range => hf a m n b (by omega)) hi
    obtain ⟨le, eq⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
    rw [visitLR.eq_2, he]
    apply ih₂ (z, p, q) _ hz
    intro a m n b range
    dsimp only at range
    exact hf a m n b (by omega)

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive_is_Some']
theorem visitFreezeSensitive_is_Some' {A : Type _} (GI : A → Nat → Prop)
    (l : Loc) (f : A → Loc → Nat → Bool → Option A) (a : A) (T : Ty)
    (hf : ∀ a (i j : Nat) b, i ≤ j ∧ j ≤ tsize T → GI a i →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ GI a' j)
    (hi : GI a 0) :
    ∃ a', visitFreezeSensitive l T f a = some a' ∧ GI a' (tsize T) := by
  rw [visitFreezeSensitive]
  obtain ⟨a₁, i, j, he, h₁⟩ := visitFreezeSensitive'_is_Some GI l f a 0 0 T
    (fun x m n b hr => hf x m n b (by omega)) hi
  rw [he]
  obtain ⟨_, eq⟩ := visitFreezeSensitive'_offsets _ _ _ _ _ _ _ _ _ he
  obtain ⟨a₂, he₂, h₂⟩ := hf a₁ i (j+i) true (by omega) h₁
  rw [show (((j + i : Nat) : Int) - i).toNat = j by omega] at he₂
  exact ⟨a₂, he₂, by rw [show tsize T = j+i by omega]; exact h₂⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive_is_Some'_2]
theorem visitFreezeSensitive_is_Some'_2 {A : Type _} (GI : A → Nat → Prop)
    (l : Loc) (f : A → Loc → Nat → Bool → Option A) (a : A) (T : Ty)
    (hf : ∀ a (i j : Nat) b, i ≤ j ∧ j ≤ tsize T → GI a i →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ GI a' j)
    (hi : GI a 0) :
    (visitFreezeSensitive l T f a).isSome := by
  obtain ⟨a', he, _⟩ := visitFreezeSensitive_is_Some' GI l f a T hf hi
  exact Option.isSome_iff_exists.mpr ⟨a', he⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive_is_Some]
theorem visitFreezeSensitive_is_Some {A : Type _} (l : Loc) (f : A → Loc → Nat → Bool → Option A)
    (a : A) (T : Ty) (hf : ∀ a (i j : Nat) b, i ≤ j ∧ j ≤ tsize T →
      (f a (l +ₗ i) ((j : Int) - i).toNat b).isSome) :
    (visitFreezeSensitive l T f a).isSome := by
  have step : ∀ a (i j : Nat) b, i ≤ j ∧ j ≤ tsize T → True →
      ∃ a', f a (l +ₗ i) ((j : Int) - i).toNat b = some a' ∧ True := by
    intro x i j b le _
    obtain ⟨y, he⟩ := Option.isSome_iff_exists.mp (hf x i j b le)
    exact ⟨y, he, trivial⟩
  obtain ⟨a', he, _⟩ := visitFreezeSensitive_is_Some' (fun _ _ => True) l f a T step trivial
  exact Option.isSome_iff_exists.mpr ⟨a', he⟩

@[rocq_alias simuliris.stacked_borrows.steps_progress.access1_find_granting_agree]
theorem access1_findGranting_agree (stk : Stack) (kind : AccessKind) (bor : Tag) (cids : CallIdSet)
    (i₁ i₂ : Nat) (pm₁ : Permission) (stk₂ : Stack)
    (fi : findGranting stk kind bor = some (i₁, pm₁))
    (h : access1 stk kind bor cids = some (i₂, stk₂)) : i₁ = i₂ := by
  rw [access1, fi] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  cases kind with
  | read =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    rfl
  | write =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.find_granting_write]
theorem findGranting_write (stk : Stack) (bor : Tag) (i : Nat) (pi : Permission)
    (h : findGranting stk .write bor = some (i, pi)) : pi ≠ .disabled ∧ pi ≠ .sharedReadOnly := by
  obtain ⟨⟨j, it⟩, hf, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  obtain ⟨_, ⟨gr, _⟩, _⟩ := (list_find_Some _ _ j it).mp hf
  cases e : it.perm <;> simp_all [grants]

/-- As in the source, the access premise is stronger than needed for a shared
    read-write grant, which only searches for a granting entry. -/
@[rocq_alias simuliris.stacked_borrows.steps_progress.grant_is_Some]
theorem grant_is_Some (stk : Stack) (old : Tag) (new : Item) (cids : CallIdSet) :
    let access := if grants new.perm .write then AccessKind.write else AccessKind.read
    Access1Pre cids stk access old → (grant stk old new cids).isSome := by
  intro access pre
  have ok : (findGranting stk access old).isSome := by
    obtain ⟨i, it, hi, nd, ne, he, _⟩ := pre
    exact findGranting_is_Some _ _ _
      ⟨it, List.mem_of_getElem? hi, he, nd, fun hw => ne (by rw [hw]; rfl)⟩
  obtain ⟨⟨i, pi⟩, he⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨⟨i', stk'⟩, ha⟩ := Option.isSome_iff_exists.mp (access1_is_Some _ _ _ _ pre)
  unfold grant
  simp only [← show access = (if grants new.perm .write then AccessKind.write else .read) from rfl,
    he, Option.bind_eq_bind, Option.bind_some, ha]
  cases e : new.perm <;> try rfl
  have write : access = .write := by unfold access; rw [e]; rfl
  rw [write] at he
  obtain ⟨nd, nr⟩ := findGranting_write _ _ _ _ he
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp
    (findFirstWriteIncompatible_is_Some (stk.take i) pi nd nr)
  rw [hj]
  rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.reborrowN_is_Some]
theorem reborrowN_is_Some (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (old new : Tag)
    (pm : Permission) (protector : Option CallId) (blk : ∀ m : Nat, m < n → l +ₗ m ∈ dom α) :
    let access := if grants pm .write then AccessKind.write else AccessKind.read
    (∀ (m : Nat) stk, m < n → α[l +ₗ m]? = some stk → Access1Pre cids stk access old) →
    (reborrowN α cids l n old new pm protector).isSome := by
  intro access pre
  unfold reborrowN
  apply forEach_is_Some
  · intro m hm
    rw [← Int.toNat_of_nonneg hm.1]
    exact blk _ (by omega)
  · intro m s lt he
    exact grant_is_Some _ _ _ _ (pre _ _ lt he)

@[rocq_alias simuliris.stacked_borrows.steps_progress.reborrowN_lookup]
theorem reborrowN_lookup (α₁ α₂ : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat) (old new : Tag)
    (pm : Permission) (protector : Option CallId)
    (he : reborrowN α₁ cids l n old new pm protector = some α₂) :
    (∀ m : Nat, n ≤ m → α₂[l +ₗ m]? = α₁[l +ₗ m]?) ∧
    (∀ (m : Nat) stk, m < n → α₁[l +ₗ m]? = some stk →
      ∃ stk', α₂[l +ₗ m]? = some stk' ∧
        let item := Item.mk pm new protector
        grant stk old item cids = some stk') ∧
    (∀ (m : Nat) stk', m < n → α₂[l +ₗ m]? = some stk' →
      ∃ stk, α₁[l +ₗ m]? = some stk ∧
        let item := Item.mk pm new protector
        grant stk old item cids = some stk') := by
  unfold reborrowN at he
  obtain ⟨h₁, h₂, h₃⟩ := forEach_lookup _ _ _ _ _ he
  refine ⟨?_, h₁, h₂⟩
  intro m le
  apply h₃
  intro i hi eq
  have := shiftLoc_inj l eq
  omega

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive'_is_freeze]
theorem visitFreezeSensitive'_is_freeze {A : Type _} (l : Loc)
    (f : A → Loc → Nat → Bool → Option A) (a : A) (last cur : Nat) (T : Ty) :
    isFreeze T → visitFreezeSensitive' l f a last cur T = some (a, last, cur + tsize T) := by
  refine visitFreezeSensitive'.induct
    (fun x i j t => isFreeze t → visitFreezeSensitive' l f x i j t = some (x, i, j + tsize t))
    (fun x i j ts => isFreeze (.product ts) → visitLR l f x i j ts =
      some (x, i, j + tsize (.product ts)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a last cur T
  · intro x i j n _
    rw [visitFreezeSensitive'.eq_1, tsize.eq_1]
  · intro x i j pk t _
    rw [visitFreezeSensitive'.eq_2, tsize.eq_2]
  · intro x i j t h
    rw [isFreeze.eq_3] at h
    contradiction
  · intro x i j ts _ fr
    rw [visitFreezeSensitive'.eq_4, ite_eq_left fr]
  · intro x i j ts hn fr
    exact (hn fr).elim
  · intro x i j ts _ fr
    rw [visitFreezeSensitive'.eq_5, ite_eq_left fr]
  · intro x i j ts hn _ fr
    exact (hn fr).elim
  · intro x i j ts _ fr
    rw [visitFreezeSensitive'.eq_6, ite_eq_left fr]
  · intro x i j ts hn fr
    exact (hn fr).elim
  · intro x i j _
    simp [visitLR.eq_1, tsize.eq_5]
  · intro x i j t ts ih₁ ih₂ fr
    obtain ⟨ft, fts⟩ := is_freeze_cons_product_inv _ _ fr
    rw [visitLR.eq_2, ih₁ ft]
    refine (ih₂ (x, i, j + tsize t) fts).trans ?_
    simp only [tsize.eq_5, List.foldl_cons]
    rw [← foldl_fmap_shift_init (fun n t => n + tsize t) (fun n => n + tsize t) 0 ts
      (fun _ _ _ => by omega)]
    congr 3
    omega

@[rocq_alias simuliris.stacked_borrows.steps_progress.visit_freeze_sensitive_is_freeze]
theorem visitFreezeSensitive_is_freeze {A : Type _} (l : Loc)
    (f : A → Loc → Nat → Bool → Option A) (a : A) (T : Ty) (fr : isFreeze T) :
    visitFreezeSensitive l T f a = f a l (tsize T) true := by
  rw [visitFreezeSensitive, visitFreezeSensitive'_is_freeze _ _ _ _ _ _ fr]
  simp only [shiftLoc_zero_nat, Nat.zero_add]

@[rocq_alias simuliris.stacked_borrows.steps_progress.reborrow_is_freeze_is_Some]
theorem reborrow_is_freeze_is_Some (α : Stacks) (cids : CallIdSet) (l : Loc) (old : Tag)
    (T : Ty) (kind : RefKind) (new : Tag) (prot : Option CallId)
    (blk : ∀ m : Nat, m < tsize T → l +ₗ m ∈ dom α)
    (fr : isFreeze T)
    (pre : ∀ (m : Nat) stk, m < tsize T → α[l +ₗ m]? = some stk →
      let access := match kind with
        | .sharedRef | .rawRef false => AccessKind.read
        | _ => AccessKind.write
      Access1Pre cids stk access old) :
    (reborrow α cids l old T kind new prot).isSome := by
  cases kind
  case' uniqueRef b => cases b
  case' rawRef b => cases b
  all_goals
    rw [reborrow]
    try rw [visitFreezeSensitive_is_freeze _ _ _ _ fr]
    exact reborrowN_is_Some _ _ _ _ _ _ _ _ blk pre

@[rocq_alias simuliris.stacked_borrows.steps_progress.reborrow_is_freeze_lookup]
theorem reborrow_is_freeze_lookup (α : Stacks) (cids : CallIdSet) (l : Loc) (old : Tag)
    (T : Ty) (kind : RefKind) (new : Tag) (prot : Option CallId) (α' : Stacks)
    (fr : isFreeze T) (rb : reborrow α cids l old T kind new prot = some α') :
    ∀ (m : Nat) stk', m < tsize T → α'[l +ₗ m]? = some stk' →
    ∃ stk, α[l +ₗ m]? = some stk ∧
      let pm := match kind with
        | .sharedRef | .rawRef false => Permission.sharedReadOnly
        | .uniqueRef false => Permission.unique
        | .uniqueRef true | .rawRef true => Permission.sharedReadWrite
      let item := Item.mk pm new prot
      grant stk old item cids = some stk' := by
  cases kind
  case' uniqueRef b => cases b
  case' rawRef b => cases b
  all_goals
    rw [reborrow] at rb
    try rw [visitFreezeSensitive_is_freeze _ _ _ _ fr] at rb
    exact (reborrowN_lookup _ _ _ _ _ _ _ _ _ rb).2.2

@[rocq_alias simuliris.stacked_borrows.steps_progress.retag_ref_is_freeze_is_Some]
theorem retagRef_is_freeze_is_Some (α : Stacks) (cids : CallIdSet) (nxtp : PtrId)
    (l : Loc) (old : Tag) (T : Ty) (kind : RefKind) (prot : Option CallId)
    (blk : ∀ m : Nat, m < tsize T → l +ₗ m ∈ dom α)
    (fr : isFreeze T)
    (pre : ∀ (m : Nat) stk, m < tsize T → α[l +ₗ m]? = some stk →
      let access := match kind with
        | .sharedRef | .rawRef false => AccessKind.read
        | _ => AccessKind.write
      Access1Pre cids stk access old) :
    (retagRef α cids nxtp l old T kind prot).isSome := by
  unfold retagRef
  cases he : tsize T with
  | zero => rfl
  | succ n =>
    let new := match kind with | .rawRef _ => Tag.untagged | _ => Tag.tagged nxtp
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      (reborrow_is_freeze_is_Some α cids l old T kind new prot blk fr pre)
    change ((reborrow α cids l old T kind new prot).bind fun b => some ((new, b), nxtp.succ)).isSome
    rw [ha]
    rfl

@[rocq_alias simuliris.stacked_borrows.steps_progress.valid_protector]
def ValidProtector (rkind : RetagKind) (cids : CallIdSet) (c : CallId) :=
  match rkind with | .fnEntry => c ∈ cids | _ => True

@[rocq_alias simuliris.stacked_borrows.steps_progress.pointer_kind_access]
def pointerKindAccess : PointerKind → AccessKind
  | .refPtr .mutable | .rawPtr .mutable | .boxPtr => .write
  | _ => .read

@[rocq_alias simuliris.stacked_borrows.steps_progress.valid_block]
def ValidBlock (α : Stacks) (cids : CallIdSet) (l : Loc) (tg : Tag) (pk : PointerKind) (T : Ty) :=
  isFreeze T ∧ ∀ m : Nat, m < tsize T → l +ₗ m ∈ dom α ∧ ∃ stk,
    α[l +ₗ m]? = some stk ∧ Access1Pre cids stk (pointerKindAccess pk) tg

@[rocq_alias simuliris.stacked_borrows.steps_progress.retag_is_freeze_is_Some]
theorem retag_is_freeze_is_Some (α : Stacks) (nxtp : PtrId) (cids : CallIdSet)
    (c : CallId) (l : Loc) (otg : Tag) (kind : RetagKind) (pk : PointerKind) (T : Ty)
    (loc : ValidBlock α cids l otg pk T) : (retag α nxtp cids c l otg kind pk T).isSome := by
  obtain ⟨fr, cells⟩ := loc
  have blk : ∀ m : Nat, m < tsize T → l +ₗ m ∈ dom α := fun m lt => (cells m lt).1
  have pre : ∀ (m : Nat) stk, m < tsize T → α[l +ₗ m]? = some stk →
      Access1Pre cids stk (pointerKindAccess pk) otg := by
    intro m stk lt he
    obtain ⟨_, stk', he', hp⟩ := cells m lt
    rw [he] at he'
    cases he'
    exact hp
  cases pk with
  | refPtr m =>
    cases m
    · exact retagRef_is_freeze_is_Some α cids nxtp l otg T (.uniqueRef (isTwoPhase kind))
        (addingProtector kind c) blk fr pre
    · exact retagRef_is_freeze_is_Some α cids nxtp l otg T .sharedRef
        (addingProtector kind c) blk fr pre
  | rawPtr m =>
    cases kind <;> try rfl
    apply retagRef_is_freeze_is_Some α cids nxtp l otg T
      (.rawRef (decide (m = .mutable))) none blk fr
    cases m <;> exact pre
  | boxPtr => exact retagRef_is_freeze_is_Some α cids nxtp l otg T (.uniqueRef false) none blk fr pre

@[rocq_alias simuliris.stacked_borrows.steps_progress.retag_base_step']
theorem retag_base_step' (P : Prog) (σ : State) (l : Loc) (otg ntg : Tag) (pk : PointerKind)
    (T : Ty) (kind : RetagKind) (c' : CallId) (α' : Stacks) (nxtp' : PtrId)
    (hc : c' ∈ σ.scs)
    (hr : retag σ.sst σ.snp σ.scs c' l otg kind pk T = some ((ntg, α'), nxtp')) :
    let σ' : State := ⟨σ.shp, α', σ.scs, nxtp', σ.snc⟩
    BaseStep P (.retag sb(#[.ptr l otg]) sb(#[.callId c']) pk T kind) σ sb(#[.ptr l ntg]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.retag _ _ _ _ _ _ _) (.retag _ _ _ _ _ _ _ _ _ hc hr)

@[rocq_alias simuliris.stacked_borrows.steps_progress.retag_base_step]
theorem retag_base_step (P : Prog) (σ : State) (l : Loc) (c : CallId) (otg : Tag)
    (pk : PointerKind) (T : Ty) (kind : RetagKind)
    (hc : c ∈ σ.scs) (loc : ValidBlock σ.sst σ.scs l otg pk T) (_wf : StateWf σ) :
    ∃ ntg α' nxtp', retag σ.sst σ.snp σ.scs c l otg kind pk T = some ((ntg, α'), nxtp') ∧
      let σ' : State := ⟨σ.shp, α', σ.scs, nxtp', σ.snc⟩
      BaseStep P (.retag sb(#[.ptr l otg]) sb(#[.callId c]) pk T kind) σ sb(#[.ptr l ntg]) σ' [] := by
  cases σ with | mk h α cids nxtp nxtc =>
  obtain ⟨⟨⟨ntg, α'⟩, nxtp'⟩, he⟩ := Option.isSome_iff_exists.mp
    (retag_is_freeze_is_Some α nxtp cids c l otg kind pk T loc)
  exact ⟨ntg, α', nxtp', he, retag_base_step' _ _ _ _ _ _ _ _ _ _ _ hc he⟩

end Simuliris.StackedBorrows
