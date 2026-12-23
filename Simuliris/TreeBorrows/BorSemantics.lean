/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/bor_semantics.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMapFold
public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.Locations
public meta import Lean.Elab.Tactic

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Tree Borrows memory updates, permission automaton, tree manipulation and event steps. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open GMap

@[rocq_alias simuliris.tree_borrows.bor_semantics.range'_contains]
def Range'Contains (r : Range') (l : Loc') : Prop := r.1 ≤ l ∧ l < r.1 + r.2

@[rocq_alias simuliris.tree_borrows.bor_semantics.decision_range'_contains]
instance decisionRange'Contains (r : Range') (l : Loc') : Decidable (Range'Contains r l) := by
  unfold Range'Contains
  infer_instance

@[rocq_alias simuliris.tree_borrows.bor_semantics.range_contains]
def RangeContains (r : Range) (l : Loc) : Prop := r.1 = l.1 ∧ Range'Contains r.2 l.2

@[rocq_alias simuliris.tree_borrows.bor_semantics.decision_range_contains]
instance decisionRangeContains (r : Range) (l : Loc) : Decidable (RangeContains r l) := by
  unfold RangeContains
  infer_instance

@[rocq_alias simuliris.tree_borrows.bor_semantics.range'_contains_excludes_equal]
theorem range'_contains_excludes_equal (r : Range') (z' : Int) :
    Range'Contains (r.1, r.2 + 1) z' → ¬Range'Contains (r.1 + 1, r.2) z' → r.1 = z' := by
  cases r
  unfold Range'Contains
  dsimp [Loc']
  omega

variable {X Y : Type _}

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_loc]
def memApplyLoc (fn : Option X → Option X) (z : Int) (m : GMap Loc' X) : Option (GMap Loc' X) :=
  (fn m[z]?).bind fun new => some (m.insert z new)

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_locs]
def memApplyLocs (fn : Option X → Option X) (z : Int) (sz : Nat) (m : GMap Loc' X) :
    Option (GMap Loc' X) :=
  match sz with
  | 0 => some m
  | sz' + 1 => (memApplyLoc fn z m).bind fun m' => memApplyLocs fn (z + 1) sz' m'

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_enumerate_sat]
def memEnumerateSat (fn : X → Option Y) : GMap Loc' X → GMap Int Y :=
  mapFold (fun k v acc => match fn v with
    | some vv => acc.insert k vv
    | none => acc) ∅

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_fold_apply]
def memFoldApply (fn : Option X → Option X) (locs : List Int) (m : GMap Loc' X) :
    Option (GMap Loc' X) :=
  match locs with
  | [] => some m
  | z :: locs' => (memApplyLoc fn z m).bind fun m' => memFoldApply fn locs' m'

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range']
def memApplyRange' (fn : Option X → Option X) (r : Range') : GMap Loc' X → Option (GMap Loc' X) :=
  memApplyLocs fn r.1 r.2

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range'_spec]
theorem mem_apply_range'_spec (fn : Option X → Option X) (r : Range') (z' : Int)
    (m newm : GMap Loc' X) (h : memApplyRange' fn r m = some newm) :
    if Range'Contains r z' then ∃ val, newm[z']? = some val ∧ fn m[z']? = some val
    else newm[z']? = m[z']? := by
  obtain ⟨z, sz⟩ := r
  unfold memApplyRange' at h
  induction sz generalizing z z' m newm with
  | zero =>
    have he : m = newm := Option.some.inj h
    subst newm
    rw [ite_eq_right (show ¬Range'Contains (z, 0) z' by simp [Range'Contains, Loc'])]
  | succ sz ih =>
    change memApplyLocs fn z (sz + 1) m = some newm at h
    rw [memApplyLocs, memApplyLoc] at h
    by_cases he : z = z'
    · subst z
      rw [ite_eq_left (show Range'Contains (z', sz + 1) z' by simp [Range'Contains, Loc']; omega)]
      cases hf : fn m[z']? with
      | none => rw [hf] at h; contradiction
      | some val =>
        simp only [hf, Option.bind_some] at h
        have hu := ih z' _ _ (z' + 1) h
        rw [ite_eq_right (show ¬Range'Contains (z' + 1, sz) z' by simp [Range'Contains, Loc']; omega)] at hu
        exact ⟨val, hu.trans Std.ExtTreeMap.getElem?_insert_self, rfl⟩
    · cases hf : fn m[z]? with
      | none => rw [hf] at h; contradiction
      | some val =>
        simp only [hf, Option.bind_some] at h
        have hs := ih z' _ _ (z + 1) h
        have hr : Range'Contains (z + 1, sz) z' ↔ Range'Contains (z, sz + 1) z' := by
          unfold Range'Contains
          dsimp [Loc']
          simp only [Loc'] at he z
          omega
        simp only [hr, lookup_insert_ne (Ne.symm he)] at hs
        exact hs

@[rocq_alias simuliris.tree_borrows.bor_semantics.permissions_apply_range']
def permissionsApplyRange' (pdefault : LazyPermission) (r : Range')
    (f : LazyPermission → Option LazyPermission) (ps : Permissions) : Option Permissions :=
  memApplyRange' (fun oldp => f (oldp.getD pdefault)) r ps

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range'_defined_isSome]
theorem mem_apply_range'_defined_isSome (m : GMap Int X) (fn : Option X → X) (r : Range') :
    (memApplyRange' (fun x => some (fn x)) r m).isSome := by
  obtain ⟨z, sz⟩ := r
  unfold memApplyRange'
  induction sz generalizing m z with
  | zero => rfl
  | succ sz ih => exact ih (m.insert z (fn m[z]?)) (z + 1)

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range'_defined]
def memApplyRange'Defined (fn : Option X → X) (r : Range') (m : GMap Int X) : GMap Int X :=
  (memApplyRange' (fun x => some (fn x)) r m).get (mem_apply_range'_defined_isSome m fn r)

@[rocq_alias simuliris.tree_borrows.bor_semantics.is_Some_proj_extract]
theorem is_Some_proj_extract (ox : Option X) (sx : ox.isSome) (y : X) :
    ox.get sx = y → ox = some y := by
  cases ox with
  | none => contradiction
  | some x => rintro rfl; rfl

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range'_defined_spec]
theorem mem_apply_range'_defined_spec (fn : Option X → X) (r : Range') (z : Int)
    (m newm : GMap Int X) (h : memApplyRange'Defined fn r m = newm) :
    if Range'Contains r z then ∃ val, newm[z]? = some val ∧ fn m[z]? = val
    else newm[z]? = m[z]? := by
  unfold memApplyRange'Defined at h
  have h' := is_Some_proj_extract _ _ _ h
  have hs := mem_apply_range'_spec (fun x => some (fn x)) r z m newm h'
  split at hs <;> simp_all only [ite_true, ite_false, Option.some.injEq]

@[rocq_alias simuliris.tree_borrows.bor_semantics.mem_apply_range'_defined_lookup_Some]
theorem mem_apply_range'_defined_lookup_Some (fn : Option X → X) (r : Range') (z : Int)
    (m : GMap Int X) (x : X) (h : (memApplyRange'Defined fn r m)[z]? = some x) :
    (Range'Contains r z ∧ x = fn m[z]?) ∨ (¬Range'Contains r z ∧ m[z]? = some x) := by
  have hs := mem_apply_range'_defined_spec fn r z m _ rfl
  split at hs
  · rename_i hr
    obtain ⟨v, hv, hf⟩ := hs
    exact .inl ⟨hr, (Option.some.inj (h.symm.trans hv)).trans hf.symm⟩
  · rename_i hr
    exact .inr ⟨hr, hs.symm.trans h⟩

/-- The parsing abbreviation `IsTag` in the Rocq file. -/
@[rocq_alias simuliris.tree_borrows.bor_semantics.IsTag]
abbrev IsTag (t : Tag) (it : Item) := it.itag = t

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasRootTag]
def HasRootTag (t : Tag) (br : TBranch Item) : Prop := IsTag t (root br)

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasRootTag_dec]
instance hasRootTagDec (t : Tag) (br : TBranch Item) : Decidable (HasRootTag t br) :=
  inferInstanceAs (Decidable ((root br).itag = t))

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasStrictChildTag]
def HasStrictChildTag (t' : Tag) : TBranch Item → Prop := ExistsStrictChild (IsTag t')

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasStrictChildTag_dec]
instance hasStrictChildTagDec (t' : Tag) (tr : TBranch Item) : Decidable (HasStrictChildTag t' tr) :=
  existsStrictChildDec (IsTag t') tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasImmediateChildTag]
def HasImmediateChildTag (t' : Tag) : TBranch Item → Prop := ExistsImmediateChild (IsTag t')

@[rocq_alias simuliris.tree_borrows.bor_semantics.HasImmediateChildTag_dec]
instance hasImmediateChildTagDec (t' : Tag) (tr : TBranch Item) :
    Decidable (HasImmediateChildTag t' tr) := existsImmediateChildDec (IsTag t') tr

/-- Universal over occurrences. Vacuously true when the parent tag is absent. -/
@[rocq_alias simuliris.tree_borrows.bor_semantics.StrictParentChildIn]
def StrictParentChildIn (t t' : Tag) : Tree Item → Prop :=
  EverySubtree (fun br => IsTag t (root br) → HasStrictChildTag t' br)

@[rocq_alias simuliris.tree_borrows.bor_semantics.StrictParentChildIn_dec]
instance strictParentChildInDec (t t' : Tag) (tr : Tree Item) :
    Decidable (StrictParentChildIn t t' tr) :=
  inferInstanceAs (Decidable (EverySubtree (fun br => HasRootTag t br → HasStrictChildTag t' br) tr))

@[rocq_alias simuliris.tree_borrows.bor_semantics.ParentChildIn]
def ParentChildIn (t t' : Tag) (tr : Tree Item) : Prop := t = t' ∨ StrictParentChildIn t t' tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.ParentChildIn_dec]
instance parentChildInDec (t t' : Tag) (tr : Tree Item) : Decidable (ParentChildIn t t' tr) := by
  unfold ParentChildIn
  infer_instance

@[rocq_alias simuliris.tree_borrows.bor_semantics.ImmediateParentChildIn]
def ImmediateParentChildIn (t t' : Tag) : Tree Item → Prop :=
  EverySubtree (fun br => IsTag t (root br) → HasImmediateChildTag t' br)

@[rocq_alias simuliris.tree_borrows.bor_semantics.ImmediateParentChildIn_dec]
instance immediateParentChildInDec (t t' : Tag) (tr : Tree Item) :
    Decidable (ImmediateParentChildIn t t' tr) :=
  inferInstanceAs (Decidable (EverySubtree (fun br => HasRootTag t br → HasImmediateChildTag t' br) tr))

/-- `relDec tr t t'` is the position of `t` relative to `t'`. -/
@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec]
def relDec (tr : Tree Item) (t t' : Tag) : RelPos :=
  if ParentChildIn t' t tr then
    .child (if ParentChildIn t t' tr then .this else
      .strict (if ImmediateParentChildIn t' t tr then .immediate else .furtherAway))
  else
    .foreign (if ParentChildIn t t' tr then
      .parent (if ImmediateParentChildIn t t' tr then .immediate else .furtherAway) else .cousin)

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_pos_inv]
def relPosInv : RelPos → RelPos
  | .child .this => .child .this
  | .child (.strict b) => .foreign (.parent b)
  | .foreign (.parent b) => .child (.strict b)
  | .foreign .cousin => .foreign .cousin

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_pos_inv_inv]
theorem rel_pos_inv_inv (r : RelPos) : relPosInv (relPosInv r) = r := by
  rcases r with (⟨b⟩ | _) | (⟨b⟩ | _) <;> rfl

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_flip]
theorem rel_dec_flip (tr : Tree Item) (t t' : Tag) (r : RelPos) (h : relDec tr t t' = r) :
    relDec tr t' t = relPosInv r := by
  subst r
  by_cases hp : ParentChildIn t' t tr <;> by_cases hc : ParentChildIn t t' tr <;>
    simp [relDec, hp, hc, relPosInv]

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_flip2]
theorem rel_dec_flip2 (tr : Tree Item) (t t' : Tag) :
    relDec tr t t' = relPosInv (relDec tr t' t) := rel_dec_flip tr t' t _ rfl

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_cousin_sym]
theorem rel_dec_cousin_sym (tr : Tree Item) (t t' : Tag) (h : relDec tr t t' = .foreign .cousin) :
    relDec tr t' t = .foreign .cousin := rel_dec_flip tr t t' _ h

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_this_sym]
theorem rel_dec_this_sym (tr : Tree Item) (t t' : Tag) (h : relDec tr t t' = .child .this) :
    relDec tr t' t = .child .this := rel_dec_flip tr t t' _ h

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_parent_antisym]
theorem rel_dec_parent_antisym (tr : Tree Item) (t t' : Tag) (b : Immediacy)
    (h : relDec tr t t' = .foreign (.parent b)) :
    relDec tr t' t = .child (.strict b) := rel_dec_flip tr t t' _ h

@[rocq_alias simuliris.tree_borrows.bor_semantics.rel_dec_child_antisym]
theorem rel_dec_child_antisym (tr : Tree Item) (t t' : Tag) (b : Immediacy)
    (h : relDec tr t t' = .child (.strict b)) :
    relDec tr t' t = .foreign (.parent b) := rel_dec_flip tr t t' _ h

@[rocq_alias simuliris.tree_borrows.bor_semantics.requires_init]
def requiresInit : RelPos → PermInit
  | .child _ => .init
  | .foreign _ => .lazy

@[rocq_alias simuliris.tree_borrows.bor_semantics.apply_access_perm_inner]
def applyAccessPermInner (kind : AccessKind) (rel : RelPos) (isprot : Bool) (perm : Permission) :
    Option Permission :=
  match kind, rel with
  | .read, .foreign _ =>
    match perm with
    | .cell => some .cell
    | .reserved .activable => some (.reserved (if isprot then .conflicted else .activable))
    | .active => if isprot then some .disabled else some .frozen
    | .reserved .conflicted | .reservedIM | .frozen | .disabled => some perm
  | .write, .foreign _ =>
    match perm with
    | .cell => some .cell
    | .reservedIM => if isprot then some .disabled else some .reservedIM
    | .disabled => some .disabled
    | _ => some .disabled
  | .read, .child _ =>
    match perm with
    | .disabled => none
    | _ => some perm
  | .write, .child _ =>
    match perm with
    | .cell => some .cell
    | .reserved .conflicted => if isprot then none else some .active
    | .reserved .activable | .reservedIM | .active => some .active
    | _ => none

@[rocq_alias simuliris.tree_borrows.bor_semantics.call_is_active]
def CallIsActive (c : CallId) (cids : CallIdSet) := c ∈ cids

@[rocq_alias simuliris.tree_borrows.bor_semantics.call_is_active_dec]
instance callIsActiveDec (c : CallId) (cids : CallIdSet) : Decidable (CallIsActive c cids) :=
  inferInstanceAs (Decidable (c ∈ cids))

@[rocq_alias simuliris.tree_borrows.bor_semantics.call_of_protector]
def callOfProtector : Option Protector → Option CallId
  | some ⟨_, c⟩ => some c
  | none => none

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_for_call]
def ProtectorIsForCall (c : CallId) (prot : Option Protector) := callOfProtector prot = some c

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_for_call_dec]
instance protectorIsForCallDec (c : CallId) (prot : Option Protector) :
    Decidable (ProtectorIsForCall c prot) := inferInstanceAs (Decidable (callOfProtector prot = some c))

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_active]
def ProtectorIsActive (prot : Option Protector) (cids : CallIdSet) : Prop :=
  ∃ c, ProtectorIsForCall c prot ∧ CallIsActive c cids

@[rocq_alias simuliris.tree_borrows.bor_semantics.witness_protector_is_active]
def WitnessProtectorIsActive (prot : Option Protector) (cids : CallIdSet) : Prop :=
  match prot with
  | some ⟨_, c⟩ => CallIsActive c cids
  | none => False

@[rocq_alias simuliris.tree_borrows.bor_semantics.witness_protector_is_active_dec]
instance witnessProtectorIsActiveDec (prot : Option Protector) (cids : CallIdSet) :
    Decidable (WitnessProtectorIsActive prot cids) := by
  cases prot with
  | none => exact .isFalse id
  | some p => exact callIsActiveDec p.call cids

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_active_matches_witness]
theorem protector_is_active_matches_witness (prot : Option Protector) (cids : CallIdSet) :
    WitnessProtectorIsActive prot cids ↔ ProtectorIsActive prot cids := by
  constructor
  · intro h
    rcases prot with _ | ⟨_, c⟩
    · exact False.elim h
    · exact ⟨c, rfl, h⟩
  · rintro ⟨c, hp, ha⟩
    rcases prot with _ | ⟨_, c'⟩
    · contradiction
    · have he : c' = c := Option.some.inj hp
      subst c'
      exact ha

@[rocq_alias simuliris.tree_borrows.bor_semantics.decision_equiv]
def decisionEquiv (P Q : Prop) (h : P ↔ Q) (d : Decidable P) : Decidable Q :=
  @decidable_of_iff _ P h d

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_active_dec]
instance protectorIsActiveDec (prot : Option Protector) (cids : CallIdSet) :
    Decidable (ProtectorIsActive prot cids) :=
  decisionEquiv _ _ (protector_is_active_matches_witness prot cids) inferInstance

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_strong]
def ProtectorIsStrong : Option Protector → Prop
  | some ⟨strength, _⟩ => strength = .strong
  | none => False

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_is_strong_dec]
instance protectorIsStrongDec (prot : Option Protector) : Decidable (ProtectorIsStrong prot) := by
  cases prot with
  | none => exact .isFalse id
  | some p => exact inferInstanceAs (Decidable (p.strong = .strong))

@[rocq_alias simuliris.tree_borrows.bor_semantics.apply_access_perm]
def applyAccessPerm (kind : AccessKind) (rel : RelPos) (isprot : Bool) (operm : LazyPermission) :
    Option LazyPermission :=
  let old := operm.perm
  (applyAccessPermInner kind rel isprot old).bind fun new =>
    let newInit := mostInit operm.initialized (requiresInit rel)
    (match newInit with
    | .init =>
      if isprot then
        match new with
        | .disabled => none
        | _ => some new
      else some new
    | .lazy => some new).bind fun validated => some ⟨newInit, validated⟩

/-- A successful access updates the permission and its initialization bit.
Validation rejects disabling an initialized, protected location. -/
theorem applyAccessPerm_eq_some_iff {acc : AccessKind} {rel : RelPos} {ip : Bool} {p q : LazyPermission} :
    applyAccessPerm acc rel ip p = some q ↔
    applyAccessPermInner acc rel ip p.perm = some q.perm ∧
    q.initialized = mostInit p.initialized (requiresInit rel) ∧
    (q.initialized = .init → ip → q.perm ≠ .disabled) := by
  rcases q with ⟨i, perm⟩
  dsimp only [applyAccessPerm]
  cases applyAccessPermInner acc rel ip p.perm with
  | none => simp
  | some new =>
    cases mostInit p.initialized (requiresInit rel) <;> cases ip <;> simp
    case' init.true => split <;> simp_all
    all_goals grind only


/-- A successful access neither creates nor destroys a cell permission. -/
theorem applyAccessPerm_cell_iff {acc : AccessKind} {rel : RelPos} {ip : Bool}
    {p q : LazyPermission} (h : applyAccessPerm acc rel ip p = some q) :
    p.perm = .cell ↔ q.perm = .cell := by
  have hx := (applyAccessPerm_eq_some_iff.mp h).1
  rw [← Option.some.injEq q.perm, ← hx]
  generalize p.perm = v
  rcases v with _|(_|_)|_|_|_|_ <;> cases acc <;> cases rel <;> simp [applyAccessPermInner]
  all_goals split <;> simp

@[rocq_alias simuliris.tree_borrows.bor_semantics.item_apply_access]
def itemApplyAccess (fn : RelPos → Bool → LazyPermission → Option LazyPermission)
    (cids : CallIdSet) (rel : RelPos) (r : Range') (it : Item) : Option Item :=
  let oldps := it.iperm
  let isprot := decide (ProtectorIsActive it.iprot cids)
  (permissionsApplyRange' ⟨.lazy, it.initp⟩ r (fn rel isprot) oldps).bind fun newps =>
    some ⟨it.itag, it.iprot, it.initp, newps⟩

/-- An item update preserves the protector and acts pointwise within its range. -/
theorem itemApplyAccess_spec {it it' : Item} {f C rel r} (l : Int)
    (ha : itemApplyAccess f C rel r it = some it') :
    it'.iprot = it.iprot ∧
    if Range'Contains r l then
      f rel (decide (ProtectorIsActive it.iprot C)) (itemLookup it l) = some (itemLookup it' l)
    else itemLookup it' l = itemLookup it l := by
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha
  obtain ⟨ps, hps, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  refine ⟨rfl, ?_⟩
  have h := mem_apply_range'_spec _ _ l _ _ hps
  dsimp only [itemLookup]
  split at h
  · obtain ⟨v, hv, hs⟩ := h
    rw [ite_eq_left (by assumption), hv, Option.getD_some]
    exact hs
  · rw [ite_eq_right (by assumption), h]

@[rocq_alias simuliris.tree_borrows.bor_semantics.nonchildren_only]
def nonchildrenOnly (fn : RelPos → Bool → LazyPermission → Option LazyPermission)
    (rel : RelPos) (isprot : Bool) (perm : LazyPermission) : Option LazyPermission :=
  match rel with
  | .foreign (.parent _) => some perm
  | _ => fn rel isprot perm

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_apply_access]
def treeApplyAccess (fn : RelPos → Bool → LazyPermission → Option LazyPermission)
    (cids : CallIdSet) (accessTag : Tag) (r : Range') (tr : Tree Item) : Option (Tree Item) :=
  let app := fun it : Item => itemApplyAccess fn cids (relDec tr accessTag it.itag) r it
  joinNodes (mapNodes app tr)

@[rocq_alias simuliris.tree_borrows.bor_semantics.init_perms]
def initPerms (perm : Permission) (off : Int) (sz : Nat) : Permissions :=
  memApplyRange'Defined (fun _ => ⟨.init, perm⟩) (off, sz) ∅

@[rocq_alias simuliris.tree_borrows.bor_semantics.initial_item]
def initialItem (t : Tag) (off : Int) (sz : Nat) : Item :=
  ⟨t, none, .disabled, initPerms .active off sz⟩

@[rocq_alias simuliris.tree_borrows.bor_semantics.init_tree]
def initTree (t : Tag) (off : Int) (sz : Nat) : Tree Item :=
  .branch (initialItem t off sz) .empty .empty

@[rocq_alias simuliris.tree_borrows.bor_semantics.extend_trees]
def extendTrees (t : Tag) (blk : Block) (off : Int) (sz : Nat) (ts : Trees) : Trees :=
  ts.insert blk (initTree t off sz)

@[rocq_alias simuliris.tree_borrows.bor_semantics.maybe_non_children_only]
def maybeNonChildrenOnly (b : Bool) := if b then nonchildrenOnly else fun x => x

@[rocq_alias simuliris.tree_borrows.bor_semantics.maybe_non_children_only_no_effect]
theorem maybe_non_children_only_no_effect (b1 : Bool)
    (fn : RelPos → Bool → LazyPermission → Option LazyPermission) (rel : RelPos) (ip : Bool)
    (perm : LazyPermission) (hn : ∀ b, rel ≠ .foreign (.parent b)) :
    maybeNonChildrenOnly b1 fn rel ip perm = fn rel ip perm := by
  cases b1 <;> rcases rel with (⟨b⟩ | _) | (⟨b⟩ | _) <;> first | rfl | exact (hn b rfl).elim

@[rocq_alias simuliris.tree_borrows.bor_semantics.maybe_non_children_only_effect_or_nop]
theorem maybe_non_children_only_effect_or_nop (b1 : Bool)
    (fn : RelPos → Bool → LazyPermission → Option LazyPermission) (rel : RelPos) :
    (∀ ip perm, maybeNonChildrenOnly b1 fn rel ip perm = fn rel ip perm) ∨
    (∀ ip perm, maybeNonChildrenOnly b1 fn rel ip perm = some perm) := by
  cases b1 <;> rcases rel with (⟨b⟩ | _) | (⟨b⟩ | _) <;>
    first | exact .inl (fun _ _ => rfl) | exact .inr (fun _ _ => rfl)

@[rocq_alias simuliris.tree_borrows.bor_semantics.maybe_non_children_only_effect_or_nop_strong]
theorem maybe_non_children_only_effect_or_nop_strong (b1 : Bool)
    (fn : RelPos → Bool → LazyPermission → Option LazyPermission) (rel : RelPos) :
    (∀ ip perm, maybeNonChildrenOnly b1 fn rel ip perm = fn rel ip perm ∧
      (b1 ≠ true ∨ ∀ b, rel ≠ .foreign (.parent b))) ∨
    (∀ ip perm, maybeNonChildrenOnly b1 fn rel ip perm = some perm ∧
      b1 = true ∧ ∃ b, rel = .foreign (.parent b)) := by
  cases b1 <;> rcases rel with (⟨b⟩ | _) | (⟨b⟩ | _) <;>
    simp [maybeNonChildrenOnly, nonchildrenOnly]

@[rocq_alias simuliris.tree_borrows.bor_semantics.memory_access_maybe_nonchildren_only]
def memoryAccessMaybeNonchildrenOnly (b : Bool) (kind : AccessKind) (cids : CallIdSet)
    (tg : Tag) (r : Range') (tr : Tree Item) : Option (Tree Item) :=
  treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm kind)) cids tg r tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.memory_access]
def memoryAccess := memoryAccessMaybeNonchildrenOnly false

@[rocq_alias simuliris.tree_borrows.bor_semantics.memory_access_nonchildren_only]
def memoryAccessNonchildrenOnly := memoryAccessMaybeNonchildrenOnly true

@[rocq_alias simuliris.tree_borrows.bor_semantics.protector_end_action]
def protectorEndAction (ls : LazyPermission) : Option AccessKind :=
  match ls.initialized with
  | .init =>
    match ls.perm with
    | .cell => none
    | .active => some .write
    | _ => some .read
  | .lazy => none

@[rocq_alias simuliris.tree_borrows.bor_semantics.memory_deallocate]
def memoryDeallocate (cids : CallIdSet) (t : Tag) (r : Range') (tr : Tree Item) : Option (Tree Item) :=
  let postWrite := memoryAccess .write cids t r tr
  let findStrongProt := fun it : Item =>
    if decide (ProtectorIsStrong it.iprot) && decide (ProtectorIsActive it.iprot cids) &&
        decide (ExistsEntry (fun _ lp => (protectorEndAction lp).isSome) it.iperm)
    then none else some it
  postWrite.bind fun tr' => joinNodes (mapNodes findStrongProt tr')

@[rocq_alias simuliris.tree_borrows.bor_semantics.witness_transition]
def WitnessTransition : Permission → Permission → Prop
  | .reserved .activable, .reserved .conflicted
  | .reserved _, .active
  | .reservedIM, .active
  | .active, .frozen
  | .frozen, .disabled => True
  | _, _ => False

@[rocq_alias simuliris.tree_borrows.bor_semantics.witness_reach]
inductive WitnessReach : Permission → Permission → Prop where
  | refl {p p'} (he : p = p') : WitnessReach p p'
  | step {p p'} (p'' : Permission) (ht : WitnessTransition p p'') (hr : WitnessReach p'' p') :
      WitnessReach p p'

attribute [rocq_alias simuliris.tree_borrows.bor_semantics.witness_reach_refl] WitnessReach.refl
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.witness_reach_step] WitnessReach.step

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach]
def Reach : Permission → Permission → Prop
  | .reservedIM, .reservedIM | .reservedIM, .active | .reservedIM, .frozen | .reservedIM, .disabled
  | .reserved .activable, .reserved .activable | .reserved .activable, .reserved .conflicted | .reserved .activable, .active | .reserved .activable, .frozen | .reserved .activable, .disabled
  | .reserved .conflicted, .reserved .conflicted | .reserved .conflicted, .active | .reserved .conflicted, .frozen | .reserved .conflicted, .disabled
  | .active, .active | .active, .frozen | .active, .disabled
  | .frozen, .frozen | .frozen, .disabled
  | .disabled, .disabled
  | .cell, .cell => True
  | _, _ => False

@[rocq_alias simuliris.tree_borrows.bor_semantics.freeze_like]
def FreezeLike (p : Permission) : Prop := Reach .frozen p ∨ p = .reserved .conflicted

section Inversion
open Lean Elab Tactic

private meta def reachHyp (head : Name) : TacticM Lean.Ident := do
  for decl in (← getLCtx).getFVarIds.reverse do
    if (← decl.getType).isAppOf head then
      return mkIdent (← decl.getUserName)
  throwError "no hypothesis with head {head}"

@[rocq_alias simuliris.tree_borrows.bor_semantics.destruct_permission]
meta def destructPermission : TacticM Unit := withMainContext do
  let p ← reachHyp ``Permission
  evalTactic (← `(tactic| rcases $p:ident with _ | (_ | _) | _ | _ | _ | _))

scoped elab "destruct_permission" : tactic => destructPermission

@[rocq_alias simuliris.tree_borrows.bor_semantics.invert_reach]
meta def invertReach : TacticM Unit := withMainContext do
  let h ← reachHyp ``WitnessReach
  evalTactic (← `(tactic| rcases $h:ident with ⟨he⟩ | ⟨p, ht, hr⟩ <;> try cases he))

scoped elab "invert_reach" : tactic => invertReach

@[rocq_alias simuliris.tree_borrows.bor_semantics.invert_transition]
meta def invertTransition : TacticM Unit := withMainContext do
  let h ← reachHyp ``WitnessTransition
  evalTactic (← `(tactic| first | exact False.elim $h | (change True at $h:ident; clear $h:ident)))

scoped elab "invert_transition" : tactic => invertTransition

scoped syntax (name := reachInversionStrategy) "reach_inversion_strategy" : tactic
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.reach_inversion_strategy] reachInversionStrategy
macro_rules
  | `(tactic| reach_inversion_strategy) =>
    `(tactic| first | destruct_permission | invert_transition | invert_reach)

end Inversion

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach_complete]
theorem reach_complete (p p' : Permission) : WitnessReach p p' → Reach p p' := by
  repeat' destruct_permission
  all_goals intro h
  all_goals try exact True.intro
  all_goals repeat' reach_inversion_strategy

scoped syntax (name := witnessReachSolve) "witness_reach_solve" : tactic
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.witness_reach_solve] witnessReachSolve
macro_rules
  | `(tactic| witness_reach_solve) => `(tactic|
    first
    | exact WitnessReach.refl rfl
    | refine WitnessReach.step (.reserved .conflicted) True.intro ?_
    | refine WitnessReach.step .active True.intro ?_
    | refine WitnessReach.step .frozen True.intro ?_
    | refine WitnessReach.step .disabled True.intro ?_)

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach_sound]
theorem reach_sound (p p' : Permission) : Reach p p' → WitnessReach p p' := by
  repeat' destruct_permission
  all_goals intro h
  all_goals try exact False.elim h
  all_goals repeat' witness_reach_solve

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach_correct]
theorem reach_correct (p p' : Permission) : Reach p p' ↔ WitnessReach p p' :=
  ⟨reach_sound p p', reach_complete p p'⟩

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach_reflexive]
theorem reach_reflexive (p q : Permission) (he : p = q) : Reach p q :=
  (reach_correct p q).mpr (.refl he)

@[rocq_alias simuliris.tree_borrows.bor_semantics.reach_transitive]
theorem reach_transitive (p p' p'' : Permission) : Reach p p' → Reach p' p'' → Reach p p'' := by
  simp only [reach_correct]
  intro h h'
  induction h with
  | refl he => subst he; exact h'
  | step q ht _ ih => exact .step q ht (ih h')

@[rocq_alias simuliris.tree_borrows.bor_semantics.not_is_negb]
theorem not_is_negb (b : Bool) : b = false ↔ ¬b = true := by cases b <;> simp

@[rocq_alias simuliris.tree_borrows.bor_semantics.IsTag_reverse]
theorem IsTag_reverse (it it' : Item) (h : IsTag it.itag it') : IsTag it'.itag it :=
  Eq.symm h

@[rocq_alias simuliris.tree_borrows.bor_semantics.apply_access_idempotent]
theorem apply_access_idempotent {kind : AccessKind} {rel : RelPos} (isprot isprot' : Bool)
    {perm perm' : LazyPermission} (protIncr : if isprot then True else isprot' = false)
    (acc1 : applyAccessPerm kind rel isprot perm = some perm')
    (_witness : ∃ x, x = (((((kind, rel), perm), perm'), isprot), isprot')) :
    applyAccessPerm kind rel isprot' perm' = some perm' := by
  obtain ⟨ini, p⟩ := perm
  obtain ⟨ini', p'⟩ := perm'
  cases kind <;> cases rel <;> cases isprot <;> cases ini <;>
    rcases p with _ | (_ | _) | _ | _ | _ | _
  all_goals
    first
    | contradiction
    | injection acc1 with he
      cases he
      first | rfl | (cases isprot' <;> first | rfl | contradiction)

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_contains]
def TreeContains (tg : Tag) (tr : Tree Item) : Prop := ExistsNode (IsTag tg) tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_item_determined]
def TreeItemDetermined (tg : Tag) (it : Item) (tr : Tree Item) : Prop :=
  EveryNode (fun it' => IsTag tg it' → it' = it) tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.has_tag]
abbrev hasTag (tg : Tag) (it : Item) := decide (IsTag tg it)

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_count_tg]
def treeCountTg (tg : Tag) (tr : Tree Item) : Nat := countNodes (hasTag tg) tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_unique]
def TreeUnique (tg : Tag) (tr : Tree Item) : Prop := treeCountTg tg tr = 1

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_at_block]
def TreesAtBlock (prop : Tree Item → Prop) (trs : Trees) (blk : Block) : Prop :=
  match trs[blk]? with
  | none => False
  | some tr => prop tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_at_block_char]
theorem trees_at_block_char (prop : Tree Item → Prop) (trs : Trees) (blk : Block) :
    TreesAtBlock prop trs blk ↔ ∃ tr, trs[blk]? = some tr ∧ prop tr := by
  unfold TreesAtBlock
  cases trs[blk]? <;> simp

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_contain]
def TreesContain (tg : Tag) (trs : Trees) (blk : Block) :=
  TreesAtBlock (TreeContains tg) trs blk

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_item_determined]
def TreesItemDetermined (tg : Tag) (trs : Trees) (blk : Block) (it : Item) :=
  TreesAtBlock (TreeItemDetermined tg it) trs blk

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_unique]
def TreesUnique (tg : Tag) (trs : Trees) (blk : Block) (_it : Item) :=
  TreesAtBlock (TreeUnique tg) trs blk

@[rocq_alias simuliris.tree_borrows.bor_semantics.ParentChildInBlk]
def ParentChildInBlk (tg tg' : Tag) (trs : Trees) (blk : Block) :=
  TreesAtBlock (ParentChildIn tg tg') trs blk

@[rocq_alias simuliris.tree_borrows.bor_semantics.retag_perm]
def retagPerm (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) : Option Permission :=
  match pk, im, rk with
  | .shrRef, .interiorMut, _ => some .cell
  | .shrRef, _, _ => some .frozen
  | .mutRef, .interiorMut, .default | .box, .interiorMut, .default => some .reservedIM
  | .mutRef, _, _ | .box, _, _ => some (.reserved .activable)

@[rocq_alias simuliris.tree_borrows.bor_semantics.pointer_kind_to_strength]
def pointerKindToStrength : PointerKind → ProtStrong
  | .box => .weak
  | _ => .strong

@[rocq_alias simuliris.tree_borrows.bor_semantics.retag_kind_to_prot]
def retagKindToProt (cid : CallId) (rk : RetagKind) (s : ProtStrong) : Option Protector :=
  match rk with
  | .default => none
  | .fnEntry => some ⟨s, cid⟩

@[rocq_alias simuliris.tree_borrows.bor_semantics.create_new_item]
def createNewItem (tg : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (cid : CallId) :
    Option Item :=
  (retagPerm pk im rk).bind fun perm =>
    let s := pointerKindToStrength pk
    let prot := retagKindToProt cid rk s
    some ⟨tg, prot, perm, ∅⟩

@[rocq_alias simuliris.tree_borrows.bor_semantics.create_child]
def createChild (_cids : CallIdSet) (oldt newt : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cid : CallId) (tr : Tree Item) : Option (Tree Item) :=
  (createNewItem newt pk im rk cid).bind fun it => some (insertChildAt tr it (IsTag oldt))

@[rocq_alias simuliris.tree_borrows.bor_semantics.item_lazy_perm_at_loc]
def itemLazyPermAtLoc (it : Item) (l : Loc') : LazyPermission := itemLookup it l

@[rocq_alias simuliris.tree_borrows.bor_semantics.item_perm_at_loc]
def itemPermAtLoc (it : Item) (z : Loc') : Permission := (itemLazyPermAtLoc it z).perm

@[rocq_alias simuliris.tree_borrows.bor_semantics.every_tagged]
def EveryTagged (t : Tag) (P : Item → Prop) (tr : Tree Item) : Prop :=
  EveryNode (fun it => IsTag t it → P it) tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.apply_within_trees]
def applyWithinTrees (fn : Tree Item → Option (Tree Item)) (blk : Block) (trs : Trees) : Option Trees :=
  trs[blk]?.bind fun oldtr => (fn oldtr).bind fun newtr => some (trs.insert blk newtr)

@[rocq_alias simuliris.tree_borrows.bor_semantics.item_fresh_call]
def ItemFreshCall (cid : CallId) (it : Item) := ¬ProtectorIsForCall cid it.iprot

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_fresh_call]
def TreeFreshCall (cid : CallId) (tr : Tree Item) := EveryNode (ItemFreshCall cid) tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_fresh_call]
def TreesFreshCall (cid : CallId) (trs : Trees) (blk : Block) :=
  ∀ tr, trs[blk]? = some tr → TreeFreshCall cid tr

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_get_all_protected_tags_initialized_locs]
def treeGetAllProtectedTagsInitializedLocs (cid : Nat) (tr : Tree Item) :
    GSet (Tag × GMap Int AccessKind) :=
  foldNodes ∅ (fun it lacc racc =>
    (if some cid = it.iprot.map Protector.call then
      {(it.itag, memEnumerateSat protectorEndAction it.iperm)} else ∅) ∪ lacc ∪ racc) tr

-- The Rocq access-kind countability instance sends reads to true.
instance : Stdpp.FoldCode AccessKind where
  code k := Stdpp.FoldCode.code (match k with | .read => true | .write => false)
  code_inj := by
    intro a b h
    have he := Stdpp.FoldCode.code_inj h
    cases a <;> cases b <;> first | rfl | contradiction

@[rocq_alias simuliris.tree_borrows.bor_semantics.tree_access_all_protected_initialized]
def treeAccessAllProtectedInitialized (cids : CallIdSet) (cid : Nat) (tr : Tree Item) :
    Option (Tree Item) :=
  let readerLoc := fun (tg : Tag) (loc : Int) acc (tr : Tree Item) =>
    memoryAccessNonchildrenOnly acc cids tg (loc, 1) tr
  let readerLocs := fun (tg : Tag) (locs : GMap Int AccessKind) (tr : Tree Item) =>
    mapFold (fun loc acc (tr : Option (Tree Item)) => tr.bind (readerLoc tg loc acc)) (some tr) locs
  let initLocs := treeGetAllProtectedTagsInitializedLocs cid tr
  setFold (fun (tg, locs) (tr : Option (Tree Item)) => tr.bind (readerLocs tg locs)) (some tr) initLocs

@[rocq_alias simuliris.tree_borrows.bor_semantics.trees_access_all_protected_initialized]
def treesAccessAllProtectedInitialized (cids : CallIdSet) (cid : Nat) (trs : Trees) : Option Trees :=
  setFold (fun k (ts : Option Trees) =>
    ts.bind (applyWithinTrees (treeAccessAllProtectedInitialized cids cid) k)) (some trs) (dom trs)

@[rocq_alias simuliris.tree_borrows.bor_semantics.bor_step]
inductive BorStep (trs : Trees) (cids : CallIdSet) (nxtp : Nat) (nxtc : CallId) :
    Event → Trees → CallIdSet → Nat → CallId → Prop where
  | alloc (blk : Block) (off : Int) (sz : Nat) (fresh : trs[blk]? = none) (nonzero : sz > 0) :
    BorStep trs cids nxtp nxtc (.alloc blk nxtp (off, sz))
      (extendTrees nxtp blk off sz trs) cids nxtp.succ nxtc
  | copy trs' (alloc : Block) (r : Range') tg val
      (existsTag : TreesContain tg trs alloc)
      (acc : applyWithinTrees (memoryAccess .read cids tg r) alloc trs = some trs')
      (rangeSize : r.2 ≠ 0) :
    BorStep trs cids nxtp nxtc (.copy alloc tg r val) trs' cids nxtp nxtc
  | zeroCopy (alloc : Block) (r : Range') tg val (rangeSize : r.2 = 0) :
    BorStep trs cids nxtp nxtc (.copy alloc tg r val) trs cids nxtp nxtc
  | write trs' (alloc : Block) (r : Range') tg val
      (existsTag : TreesContain tg trs alloc)
      (acc : applyWithinTrees (memoryAccess .write cids tg r) alloc trs = some trs')
      (rangeSize : r.2 ≠ 0) :
    BorStep trs cids nxtp nxtc (.write alloc tg r val) trs' cids nxtp nxtc
  | zeroWrite (alloc : Block) (r : Range') tg val (rangeSize : r.2 = 0) :
    BorStep trs cids nxtp nxtc (.write alloc tg r val) trs cids nxtp nxtc
  | retag trs' trs'' parentt (alloc : Block) (r : Range') pk im cid rk
      (el : cid ∈ cids) (existsTag : TreesContain parentt trs alloc)
      (freshChild : ¬TreesContain nxtp trs alloc)
      (retagEffect : applyWithinTrees (createChild cids parentt nxtp pk im rk cid) alloc trs = some trs')
      (readOnRebor : applyWithinTrees (memoryAccess .read cids nxtp r) alloc trs' = some trs'') :
    BorStep trs cids nxtp nxtc (.retag alloc r parentt nxtp pk im cid rk) trs'' cids nxtp.succ nxtc
  | retagNoop parentt (alloc : Block) (r : Range') pk im cid rk
      (el : cid ∈ cids) (existsTag : TreesContain parentt trs alloc)
      (isNoop : retagPerm pk im rk = none) :
    BorStep trs cids nxtp nxtc (.retag alloc r parentt parentt pk im cid rk) trs cids nxtp nxtc
  | dealloc trs' (alloc : Block) tg (r : Range') (existsTag : TreesContain tg trs alloc)
      (acc : applyWithinTrees (memoryDeallocate cids tg r) alloc trs = some trs') :
    BorStep trs cids nxtp nxtc (.dealloc alloc tg r) (trs'.erase alloc) cids nxtp nxtc
  | initCall :
    BorStep trs cids nxtp nxtc (.initCall nxtc) trs ({nxtc} ∪ cids) nxtp nxtc.succ
  | endCall c trs' (el : c ∈ cids)
      (readOnUnprot : treesAccessAllProtectedInitialized cids c trs = some trs') :
    BorStep trs cids nxtp nxtc (.endCall c) trs' (cids \ {c}) nxtp nxtc

attribute [rocq_alias simuliris.tree_borrows.bor_semantics.AllocIS] BorStep.alloc
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.CopyIS] BorStep.copy
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.ZeroCopyIS] BorStep.zeroCopy
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.WriteIS] BorStep.write
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.ZeroWriteIS] BorStep.zeroWrite
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.RetagIS] BorStep.retag
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.RetagNoopIS] BorStep.retagNoop
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.DeallocIS] BorStep.dealloc
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.InitCallIS] BorStep.initCall
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.EndCallIS] BorStep.endCall

@[rocq_alias simuliris.tree_borrows.bor_semantics.bor_steps]
inductive BorSteps : Trees → CallIdSet → Nat → CallId →
    List Event → Trees → CallIdSet → Nat → CallId → Prop where
  | done {trs cids nxtp nxtc} : BorSteps trs cids nxtp nxtc [] trs cids nxtp nxtc
  | more {trs cids nxtp nxtc} (evt : Event) (evts : List Event)
      (trs₁ : Trees) (cids₁ : CallIdSet) (nxtp₁ : Nat) (nxtc₁ : CallId)
      (trs₂ : Trees) (cids₂ : CallIdSet) (nxtp₂ : Nat) (nxtc₂ : CallId)
      (head : BorStep trs cids nxtp nxtc evt trs₁ cids₁ nxtp₁ nxtc₁)
      (rest : BorSteps trs₁ cids₁ nxtp₁ nxtc₁ evts trs₂ cids₂ nxtp₂ nxtc₂) :
    BorSteps trs cids nxtp nxtc (evt :: evts) trs₂ cids₂ nxtp₂ nxtc₂

attribute [rocq_alias simuliris.tree_borrows.bor_semantics.BorStepsDone] BorSteps.done
attribute [rocq_alias simuliris.tree_borrows.bor_semantics.BorStepsMore] BorSteps.more

namespace BorSemantics

@[rocq_alias simuliris.tree_borrows.bor_semantics.unpack_option]
def unpackOption {A : Type _} (o : Option A) {oo : A} (_heq : o = some oo) : A := oo

local notation "unwrap " k:max => unpackOption k rfl

@[rocq_alias simuliris.tree_borrows.bor_semantics.initial_tree]
def initialTree := initTree 1 0 4

@[rocq_alias simuliris.tree_borrows.bor_semantics.with_one_child]
def withOneChild := unwrap (createChild ∅ 1 2 .mutRef .tyFrz .default 0 initialTree)

@[rocq_alias simuliris.tree_borrows.bor_semantics.with_two_children]
def withTwoChildren := unwrap (createChild ∅ 1 3 .mutRef .tyFrz .default 0 withOneChild)

@[rocq_alias simuliris.tree_borrows.bor_semantics.with_three_children]
def withThreeChildren := unwrap (createChild ∅ 2 4 .mutRef .tyFrz .default 0 withTwoChildren)

example : relDec withThreeChildren 1 1 = .child .this := rfl
example : relDec withThreeChildren 1 2 = .foreign (.parent .immediate) := rfl
example : relDec withThreeChildren 1 3 = .foreign (.parent .immediate) := rfl
example : relDec withThreeChildren 1 4 = .foreign (.parent .furtherAway) := rfl
example : relDec withThreeChildren 2 1 = .child (.strict .immediate) := rfl
example : relDec withThreeChildren 2 2 = .child .this := rfl
example : relDec withThreeChildren 2 3 = .foreign .cousin := rfl
example : relDec withThreeChildren 2 4 = .foreign (.parent .immediate) := rfl
example : relDec withThreeChildren 3 1 = .child (.strict .immediate) := rfl
example : relDec withThreeChildren 3 2 = .foreign .cousin := rfl
example : relDec withThreeChildren 3 3 = .child .this := rfl
example : relDec withThreeChildren 3 4 = .foreign .cousin := rfl
example : relDec withThreeChildren 4 1 = .child (.strict .furtherAway) := rfl
example : relDec withThreeChildren 4 2 = .child (.strict .immediate) := rfl
example : relDec withThreeChildren 4 3 = .foreign .cousin := rfl
example : relDec withThreeChildren 4 4 = .child .this := rfl

end BorSemantics
end Simuliris.TreeBorrows
