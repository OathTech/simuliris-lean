/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/steps_progress.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.StepsWf

/-! Success and failure of borrow operations and the corresponding base steps. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap

@[rocq_alias simuliris.tree_borrows.steps_progress.alloc_base_step]
theorem alloc_base_step (P : Prog) (σ : State) (sz : Nat) (hw : StateWf σ) (hs : sz > 0) :
    let l : Loc := (freshBlock σ.shp, 0)
    let t := σ.snp
    let σ' : State := ⟨initMem l sz σ.shp, extendTrees t l.1 0 sz σ.strs, σ.scs, t.succ, σ.snc⟩
    BaseStep P (.alloc sz) σ (.place l t sz) σ' [] := by
  refine .headImpure σ _ _ _ _ _ _ _ _ _ (.alloc _ _) (.alloc _ _ _ ?_ hs)
  have hf := is_fresh_block σ.shp
  suffices freshBlock σ.shp ∉ dom σ.strs by simpa using this
  rw [hw.dom]
  intro hm
  obtain ⟨⟨blk, z⟩, he, ht⟩ := (Iris.Std.FiniteSet.mem_map _ _ _).mp hm
  change blk = _ at he
  subst blk
  exact hf z ht

@[rocq_alias simuliris.tree_borrows.steps_progress.apply_access_success_condition]
theorem apply_access_success_condition (tr : Tree Item) (cids : CallIdSet) (accessTag : Tag)
    (r : Range') (fn : RelPos → Bool → LazyPermission → Option LazyPermission) :
    EveryNode (fun it => (itemApplyAccess fn cids (relDec tr accessTag it.itag) r it).isSome) tr ↔
    (treeApplyAccess fn cids accessTag r tr).isSome := by
  dsimp only [treeApplyAccess]
  rw [join_success_condition, everyNode_map]
  rfl

@[rocq_alias simuliris.tree_borrows.steps_progress.apply_access_fail_condition]
theorem apply_access_fail_condition (tr : Tree Item) (cids : CallIdSet) (accessTag : Tag)
    (r : Range') (fn : RelPos → Bool → LazyPermission → Option LazyPermission) :
    ExistsNode (fun it => itemApplyAccess fn cids (relDec tr accessTag it.itag) r it = none) tr ↔
    treeApplyAccess fn cids accessTag r tr = none := by
  dsimp only [treeApplyAccess]
  rw [join_fail_condition, existsNode_map]
  rfl

@[rocq_alias simuliris.tree_borrows.steps_progress.mem_apply_range'_success_condition]
theorem mem_apply_range'_success_condition {X : Type _} (m : GMap Int X) (fn : Option X → Option X)
    (r : Range') : (∀ l : Int, Range'Contains r l → (fn m[l]?).isSome) ↔
    (memApplyRange' fn r m).isSome := by
  obtain ⟨z, sz⟩ := r
  change Int at z
  induction sz generalizing m z with
  | zero =>
    refine ⟨fun _ => rfl, fun _ l h => ?_⟩
    dsimp [Range'Contains, Loc'] at h
    omega
  | succ sz ih =>
    constructor
    · intro perLoc
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (perLoc z (by dsimp [Range'Contains, Loc']; omega))
      dsimp only [memApplyRange']
      rw [memApplyLocs, memApplyLoc, hx, Option.bind_some, Option.bind_some]
      apply (ih _ (z + 1)).mp
      intro l hl
      dsimp [Range'Contains, Loc'] at hl
      rw [lookup_insert_ne (by omega)]
      apply perLoc
      dsimp [Range'Contains, Loc']
      omega
    · intro h l hl
      obtain ⟨m', hm⟩ := Option.isSome_iff_exists.mp h
      dsimp only [memApplyRange'] at hm
      rw [memApplyLocs] at hm
      obtain ⟨m₂, hloc, hm⟩ := Option.bind_eq_some_iff.mp hm
      by_cases he : l = z
      · subst l
        unfold memApplyLoc at hloc
        obtain ⟨x, hx, hloc⟩ := Option.bind_eq_some_iff.mp hloc
        exact Option.isSome_iff_exists.mpr ⟨x, hx⟩
      · have hsub : Range'Contains (z + 1, sz) l := by
          dsimp [Range'Contains, Loc'] at hl ⊢
          omega
        have heq : m₂[l]? = m[l]? := by
          unfold memApplyLoc at hloc
          obtain ⟨x, _, hloc⟩ := Option.bind_eq_some_iff.mp hloc
          cases hloc
          exact lookup_insert_ne he
        rw [← heq]
        exact (ih m₂ (z + 1)).mpr (Option.isSome_iff_exists.mpr ⟨m', hm⟩) l hsub

@[rocq_alias simuliris.tree_borrows.steps_progress.mem_apply_range'_fail_condition]
theorem mem_apply_range'_fail_condition {X : Type _} (m : GMap Int X) (fn : Option X → Option X)
    (r : Range') : memApplyRange' fn r m = none ↔
    ∃ l : Int, Range'Contains r l ∧ fn m[l]? = none := by
  obtain ⟨z, n⟩ := r
  change Int at z
  dsimp [memApplyRange', Range'Contains, Loc']
  induction n generalizing m z with
  | zero =>
    refine ⟨fun h => by contradiction, ?_⟩
    rintro ⟨l, ⟨_, _⟩, _⟩
    omega
  | succ n ih =>
    rw [memApplyLocs]
    constructor
    · intro h
      cases hx : memApplyLoc fn z m with
      | none =>
        refine ⟨z, by omega, ?_⟩
        unfold memApplyLoc at hx
        cases he : fn m[z]? with
        | none => rfl
        | some => rw [he] at hx; contradiction
      | some x =>
        rw [hx, Option.bind_some] at h
        obtain ⟨l, hl, he⟩ := (ih x (z + 1)).mp h
        refine ⟨l, by omega, ?_⟩
        unfold memApplyLoc at hx
        obtain ⟨v, _, hx⟩ := Option.bind_eq_some_iff.mp hx
        cases hx
        rwa [lookup_insert_ne (by omega)] at he
    · rintro ⟨l, hl, he⟩
      by_cases hne : l = z
      · subst l
        rw [memApplyLoc, he]
        rfl
      cases hx : memApplyLoc fn z m with
      | none => rfl
      | some x =>
        rw [Option.bind_some]
        apply (ih _ _).mpr
        refine ⟨l, by omega, ?_⟩
        unfold memApplyLoc at hx
        obtain ⟨v, _, hx⟩ := Option.bind_eq_some_iff.mp hx
        cases hx
        rwa [lookup_insert_ne hne]

@[rocq_alias simuliris.tree_borrows.steps_progress.is_access_compatible]
def IsAccessCompatible (tr : Tree Item) (cids : CallIdSet) (tg : Tag) (r : Range') (kind : AccessKind)
    (it : Item) : Prop :=
  ∀ l, Range'Contains r l →
    let initial := itemLookup it l
    let protected' := decide (ProtectorIsActive it.iprot cids)
    let rd := relDec tr tg it.itag
    ∃ post, applyAccessPermInner kind rd protected' initial.perm = some post ∧
      (post = .disabled → mostInit initial.initialized (requiresInit rd) = .lazy ∨ protected' = false)

@[rocq_alias simuliris.tree_borrows.steps_progress.option_bind_always_some]
theorem option_bind_always_some {X Y : Type _} (o : Option X) (fn : X → Option Y)
    (ho : o.isSome) (hf : ∀ i, (fn i).isSome) : (o.bind fn).isSome := by
  cases o with
  | none => contradiction
  | some x => exact hf x

@[rocq_alias simuliris.tree_borrows.steps_progress.option_bind_assoc]
theorem option_bind_assoc {X Y Z : Type _} (o : Option X) (f : X → Option Y) (g : Y → Option Z) :
    (o.bind fun i => f i).bind (fun i => g i) = o.bind (fun i => (f i).bind fun j => g j) := by
  cases o <;> rfl

@[rocq_alias simuliris.tree_borrows.steps_progress.all_access_compatible_implies_access_success]
theorem all_access_compatible_implies_access_success (kind : AccessKind) (tr : Tree Item)
    (cids : CallIdSet) (tg : Tag) (r : Range') (hc : EveryNode (IsAccessCompatible tr cids tg r kind) tr) :
    (memoryAccess kind cids tg r tr).isSome := by
  apply (apply_access_success_condition _ _ _ _ (applyAccessPerm kind)).mp
  apply everyNode_increasing _ _ _ hc
  rw [everyNode_eqv_universal]
  intro it _ h
  dsimp only [itemApplyAccess, permissionsApplyRange']
  refine option_bind_always_some _ _ ?_ (fun _ => rfl)
  apply (mem_apply_range'_success_condition _ _ _).mp
  intro l hl
  obtain ⟨post, he, hd⟩ := h l hl
  change (applyAccessPerm kind (relDec tr tg it.itag) (decide (ProtectorIsActive it.iprot cids))
    (itemLookup it l)).isSome
  dsimp only [applyAccessPerm]
  rw [← option_bind_assoc]
  refine option_bind_always_some _ _ ?_ (fun _ => rfl)
  rw [he, Option.bind_some]
  cases hi : mostInit (itemLookup it l).initialized (requiresInit (relDec tr tg it.itag)) with
  | lazy => rfl
  | init =>
    cases hp : decide (ProtectorIsActive it.iprot cids) with
    | false => rfl
    | true =>
      by_cases hpost : post = .disabled
      · rcases hd hpost with h|h
        · rw [hi] at h; contradiction
        · rw [hp] at h; contradiction
      · cases post <;> first | rfl | exact (hpost rfl).elim

@[rocq_alias simuliris.tree_borrows.steps_progress.item_deallocateable_protector]
def ItemDeallocateableProtector (cids : CallIdSet) (it : Item) : Prop :=
  match it.iprot with
  | some ⟨s, c⟩ => ¬CallIsActive c cids ∨ s = .weak
  | none => True

@[rocq_alias simuliris.tree_borrows.steps_progress.dealloc_base_step']
theorem dealloc_base_step' (P : Prog) (σ : State) (l : Loc) (tg : Tag) (sz : Nat) (α' : Trees)
    (_hw : StateWf σ) (hd : ∀ m : Int, σ.shp[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < sz)
    (hs : sz > 0) (he : TreesContain tg σ.strs l.1)
    (ha : applyWithinTrees (memoryDeallocate σ.scs tg (l.2, sz)) l.1 σ.strs = some α') :
    let σ' : State := ⟨freeMem l sz σ.shp, α'.erase l.1, σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.free (.place l tg sz)) σ tb(#[☠]) σ' [] := by
  obtain ⟨blk, off⟩ := l
  exact .headImpure σ _ _ _ _ _ _ _ _ _ (.dealloc _ _ _ _ hs hd) (.dealloc _ _ _ _ he ha)

@[rocq_alias simuliris.tree_borrows.steps_progress.read_mem_is_Some']
theorem readMem_is_Some' (l : Loc) (n : Nat) (h : Mem) :
    (∀ m : Nat, m < n → l +ₗ m ∈ dom h) ↔ (readMem l n h).isSome := by
  induction n generalizing l with
  | zero => exact ⟨fun _ => rfl, fun _ _ hm => by omega⟩
  | succ n ih =>
    specialize ih (l +ₗ 1)
    constructor
    · intro hd
      have hm : (readMem (l +ₗ 1) n h).isSome := by
        apply ih.mp
        intro m hlt
        rw [shiftLoc_assoc, show 1 + (m : Int) = ((1 + m : Nat) : Int) by omega]
        exact hd _ (by omega)
      obtain ⟨rr, hrr⟩ := Option.isSome_iff_exists.mp hm
      have h₀ := hd 0 (by omega)
      rw [Int.natCast_zero, shiftLoc_zero, mem_dom] at h₀
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h₀
      simp only [readMem, hrr, Option.bind_eq_bind, Option.bind_some, hv]
      rfl
    · intro hr
      obtain ⟨vs, he⟩ := Option.isSome_iff_exists.mp hr
      rw [readMem] at he
      simp only [Option.bind_eq_bind] at he
      obtain ⟨rr, hrr, he⟩ := option_bind_inv _ _ _ he
      obtain ⟨v, hv, _⟩ := option_bind_inv _ _ _ he
      intro m hm
      cases m with
      | zero => rw [Int.natCast_zero, shiftLoc_zero, mem_dom, hv]; rfl
      | succ m =>
        rw [show l +ₗ m.succ = l +ₗ 1 +ₗ m by rw [shiftLoc_assoc]; congr 1; omega]
        exact ih.mpr (Option.isSome_iff_exists.mpr ⟨rr, hrr⟩) m (by omega)

@[rocq_alias simuliris.tree_borrows.steps_progress.read_mem_is_Some]
theorem readMem_is_Some (l : Loc) (n : Nat) (h : Mem)
    (blk : ∀ m : Nat, m < n → l +ₗ m ∈ dom h) : (readMem l n h).isSome :=
  (readMem_is_Some' l n h).mp blk

@[rocq_alias simuliris.tree_borrows.steps_progress.read_mem_values]
theorem readMem_values (l : Loc) (n : Nat) (h : Mem) (v : Value)
    (hr : readMem l n h = some v) : v.length = n ∧ ∀ i : Nat, i < n → h[l +ₗ i]? = v[i]? := by
  induction n generalizing l v with
  | zero => cases hr; exact ⟨rfl, fun _ hi => by omega⟩
  | succ n ih =>
    rw [readMem] at hr
    simp only [Option.bind_eq_bind] at hr
    obtain ⟨rr, hrr, hr⟩ := option_bind_inv _ _ _ hr
    obtain ⟨x, hx, hr⟩ := option_bind_inv _ _ _ hr
    cases hr
    obtain ⟨hn, hrest⟩ := ih _ _ hrr
    refine ⟨by simp [hn], ?_⟩
    intro i hi
    cases i with
    | zero => rw [Int.natCast_zero, shiftLoc_zero]; exact hx
    | succ m =>
      rw [List.getElem?_cons_succ, ← hrest _ (by omega), shiftLoc_assoc,
        show (m.succ : Int) = 1 + (m : Int) by omega]

@[rocq_alias simuliris.tree_borrows.steps_progress.read_mem_values']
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

@[rocq_alias simuliris.tree_borrows.steps_progress.is_write]
def isWrite : AccessKind → Bool
  | .write => true
  | .read => false

@[rocq_alias simuliris.tree_borrows.steps_progress.apply_within_trees_unchanged]
theorem apply_within_trees_unchanged {fn : Tree Item → Option (Tree Item)} {blk : Block}
    {trs trs' : Trees} (hs : ∀ tr, trs[blk]? = some tr → fn tr = some tr)
    (h : applyWithinTrees fn blk trs = some trs') : trs' = trs := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [hs _ hl] at hf'
  cases hf'
  exact insert_id hl

@[rocq_alias simuliris.tree_borrows.steps_progress.copy_base_step']
theorem copy_base_step' (P : Prog) (σ : State) (l : Loc) (tg : Tag) (sz : Nat) (v : Value) (trs' : Trees)
    (_hw : StateWf σ) (he : TreesContain tg σ.strs l.1) (hr : readMem l sz σ.shp = some v)
    (ha : applyWithinTrees (memoryAccess .read σ.scs tg (l.2, sz)) l.1 σ.strs = some trs') :
    let σ' : State := ⟨σ.shp, trs', σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.copy (.place l tg sz)) σ (.val v) σ' [] := by
  obtain ⟨blk, off⟩ := l
  cases sz with
  | zero =>
    have heq := apply_within_trees_unchanged
      (fun _ _ => zero_sized_memory_access_unchanged false .read σ.scs tg off _) ha
    subst trs'
    exact .headImpure σ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ hr) (.zeroCopy _ _ _ _ rfl)
  | succ sz =>
    exact .headImpure σ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ hr)
      (.copy _ _ _ _ _ he ha (Nat.succ_ne_zero _))

@[rocq_alias simuliris.tree_borrows.steps_progress.write_base_step']
theorem write_base_step' (P : Prog) (σ : State) (l : Loc) (bor : Tag) (sz : Nat) (v : Value)
    (trs' : Trees) (len : v.length = sz) (blk : ∀ n : Nat, n < sz → l +ₗ n ∈ dom σ.shp)
    (he : TreesContain bor σ.strs l.1)
    (ha : applyWithinTrees (memoryAccess .write σ.scs bor (l.2, sz)) l.1 σ.strs = some trs') :
    let σ' : State := ⟨writeMem l v σ.shp, trs', σ.scs, σ.snp, σ.snc⟩
    BaseStep P (.write (.place l bor sz) (.val v)) σ tb(#[☠]) σ' [] := by
  obtain ⟨b, off⟩ := l
  cases sz with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero len
    subst v
    have heq := apply_within_trees_unchanged
      (fun _ _ => zero_sized_memory_access_unchanged false .write σ.scs bor off _) ha
    subst trs'
    exact .headImpure σ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ _ rfl blk) (.zeroWrite _ _ _ _ rfl)
  | succ sz =>
    exact .headImpure σ _ _ _ _ _ _ _ _ _
      (.write _ _ _ _ _ len (by rwa [len])) (.write _ _ _ _ _ he ha (Nat.succ_ne_zero _))

@[rocq_alias simuliris.tree_borrows.steps_progress.call_base_step]
theorem call_base_step (P : Prog) (σ : State) (name : FName) (e : Expr) (r : Result) (fn : Func)
    (he : P[name]? = some fn) (hr : toResult e = some r) :
    BaseStep P (.call tb(#[.fnPtr name]) e) σ (applyFunc fn r) σ [] :=
  .headPure σ _ _ _ (.call _ _ _ _ he hr)

@[rocq_alias simuliris.tree_borrows.steps_progress.init_call_base_step]
theorem initCall_base_step (P : Prog) (σ : State) :
    let c := σ.snc
    let σ' : State := ⟨σ.shp, σ.strs, {c} ∪ σ.scs, σ.snp, c.succ⟩
    BaseStep P .initCall σ tb(#[.callId σ.snc]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.initCall _) .initCall

@[rocq_alias simuliris.tree_borrows.steps_progress.end_call_base_step]
theorem endCall_base_step (P : Prog) (σ : State) (trs' : Trees) (c : CallId) (hc : c ∈ σ.scs)
    (hr : treesAccessAllProtectedInitialized σ.scs c σ.strs = some trs') :
    let σ' : State := ⟨σ.shp, trs', σ.scs \ {c}, σ.snp, σ.snc⟩
    BaseStep P (.endCall tb(#[.callId c])) σ tb(#[☠]) σ' [] :=
  .headImpure σ _ _ _ _ _ _ _ _ _ (.endCall _ _ rfl) (.endCall _ _ hc hr)

end Simuliris.TreeBorrows
