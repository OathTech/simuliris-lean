/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/tree_lemmas.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.TreeBorrows.Tree

/-! Joining, mapping, quantification and insertion on tilted trees. -/

@[expose] public section

namespace Simuliris.TreeBorrows

universe u v w
variable {X : Type u} {Y : Type v}

@[rocq_alias simuliris.tree_borrows.tree_lemmas.option_map_compose]
theorem option_map_compose {Z : Type w} (fn : X → Y) (fn' : Y → Z) (ox : Option X) :
    (ox.map fn).map fn' = ox.map (fn' ∘ fn) := by
  cases ox <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.option_bind_map_join]
theorem option_bind_map_join (fn : X → Option Y) :
    (fun ox : Option X => ox.bind fn) = Option.join ∘ Option.map fn := by
  funext ox
  cases ox <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.option_bind_success_step]
theorem option_bind_success_step {T : Type u} {U : Type v} (ox : Option T) (f : T → Option U) (r : U)
    (h : ox.bind f = some r) : ∃ x, ox = some x ∧ f x = some r := by
  cases ox with
  | none => contradiction
  | some x => exact ⟨x, rfl, h⟩

scoped syntax (name := optionBindSuccess) &"option_bind_success" ident ident ident : tactic
attribute [rocq_alias simuliris.tree_borrows.tree_lemmas.option_bind_success] optionBindSuccess
macro_rules
  | `(tactic| option_bind_success $h:ident $x:ident $c:ident) =>
    `(tactic| (
      first
      | replace $h:ident := option_bind_success_step _ _ _ $h:ident
      | replace $h:ident := option_bind_success_step _ _ _ (Eq.symm $h:ident)
      | obtain ⟨_, tmp⟩ := Option.isSome_iff_exists.mp $h:ident
        clear $h:ident
        have $h:ident := option_bind_success_step _ _ _ tmp
        clear tmp
      obtain ⟨$x:ident, $c:ident, $h:ident⟩ := $h:ident))

scoped macro &"option" &"step" "in" h:ident "as" x:ident ":" c:ident : tactic =>
  `(tactic| option_bind_success $h $x $c)
scoped macro &"option" &"step" "in" h:ident "as" "?" ":" c:ident : tactic =>
  `(tactic| option_bind_success $h x $c)
scoped macro &"option" &"step" "in" h:ident "as" x:ident ":" "?" : tactic =>
  `(tactic| option_bind_success $h $x hc)
scoped macro &"option" &"step" "in" h:ident "as" "?" ":" "?" : tactic =>
  `(tactic| option_bind_success $h x hc)

/- Constructor equations expose the folds to rewriting under other operations. -/
theorem mapNodes_branch (fn : X → Y) (x : X) (s c : Tree X) :
    mapNodes fn (.branch x s c) = .branch (fn x) (mapNodes fn s) (mapNodes fn c) := rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_join_nodes]
theorem join_joinNodes (tr : Tree (Option (Option X))) :
    (joinNodes tr).bind joinNodes = joinNodes (mapNodes Option.join tr) := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch, joinNodes, joinNodes, ← ihs, ← ihc]
    rcases x with _|(_|x) <;> try rfl
    all_goals cases joinNodes s <;> try rfl
    all_goals rename_i s'
    all_goals cases joinNodes c <;> try rfl
    all_goals simp only [Option.bind_some, Option.bind_none, Option.join, id_eq]
    all_goals cases joinNodes s' <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_nodes_omap_comm]
theorem joinNodes_omap_comm (fn : X → Y) (tr : Tree (Option X)) :
    joinNodes (mapNodes (Option.map fn) tr) = (joinNodes tr).map (mapNodes fn) := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch, joinNodes, joinNodes, ihs, ihc]
    cases x <;> cases joinNodes s <;> cases joinNodes c <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.map_nodes_compose]
theorem mapNodes_compose {W : Type w} {X : Type u} {Y : Type v}
    (fn : W → X) (fn' : X → Y) (tr : Tree W) :
    mapNodes fn' (mapNodes fn tr) = mapNodes (fn' ∘ fn) tr := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch, mapNodes_branch, mapNodes_branch, ihs, ihc]
    rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_nodes_delay]
theorem joinNodes_delay (fn : X → Option Y) (tr : Tree (Option X)) :
    joinNodes (mapNodes (fun x => x.bind fn) tr) =
      (joinNodes tr).bind (joinNodes ∘ mapNodes fn) := by
  rw [option_bind_map_join fn, ← mapNodes_compose, ← join_joinNodes, joinNodes_omap_comm]
  rw [show ∀ (ox : Option (Tree (Option Y))), ox.bind joinNodes = (ox.map joinNodes).join from
    fun ox => congrFun (option_bind_map_join joinNodes) ox]
  rw [option_map_compose]
  exact (congrFun (option_bind_map_join _) _).symm

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_success_condition]
theorem join_success_condition (tr : Tree (Option X)) :
    (joinNodes tr).isSome ↔ EveryNode (fun x => x.isSome) tr := by
  induction tr with
  | empty => exact iff_of_true rfl trivial
  | branch x s c ihs ihc =>
    rw [joinNodes]
    change _ ↔ x.isSome ∧ EveryNode (fun x => x.isSome) s ∧ EveryNode (fun x => x.isSome) c
    constructor
    · intro h
      option step in h as a : hx
      option step in h as b : hs
      option step in h as d : hc
      cases h
      rw [← ihs, ← ihc, hx, hs, hc]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hx, hs, hc⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihs.mpr hs)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (ihc.mpr hc)
      rw [ha, hb, hd]
      rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_fail_condition]
theorem join_fail_condition (tr : Tree (Option X)) :
    joinNodes tr = none ↔ ExistsNode (fun x => x = none) tr := by
  induction tr with
  | empty => exact iff_of_false (by intro h; cases h) id
  | branch x s c ihs ihc =>
    rw [joinNodes]
    change _ ↔ x = none ∨ ExistsNode (fun x => x = none) s ∨ ExistsNode (fun x => x = none) c
    cases x with
    | none => exact iff_of_true rfl (.inl rfl)
    | some x =>
      constructor
      · cases hs : joinNodes s with
        | none => exact fun _ => .inr (.inl (ihs.mp hs))
        | some b =>
          cases hc : joinNodes c with
          | none => exact fun _ => .inr (.inr (ihc.mp hc))
          | some d => intro h; cases h
      · rintro (h|hs|hc)
        · contradiction
        · rw [ihs.mpr hs]
          rfl
        · rw [ihc.mpr hc]
          cases joinNodes s <;> rfl

theorem EverySubtree_branch (p : TBranch X → Prop) (x : X) (s c : Tree X) :
    EverySubtree p (.branch x s c) ↔ p ((x, s), c) ∧ EverySubtree p s ∧ EverySubtree p c := Iff.rfl

theorem ExistsSubtree_branch (p : TBranch X → Prop) (x : X) (s c : Tree X) :
    ExistsSubtree p (.branch x s c) ↔ p ((x, s), c) ∨ ExistsSubtree p s ∨ ExistsSubtree p c := Iff.rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_subtree_eqv_universal]
theorem everySubtree_eqv_universal (p : TBranch X → Prop) (tr : Tree X) :
    EverySubtree p tr ↔ ∀ y : TBranch X, ExistsSubtree (Eq y) tr → p y := by
  induction tr with
  | empty => exact ⟨fun _ _ h => False.elim h, fun _ => trivial⟩
  | branch x s c ihs ihc =>
    simp only [EverySubtree_branch, ExistsSubtree_branch, ihs, ihc]
    constructor
    · rintro ⟨h, hs, hc⟩ y (rfl|hy|hy)
      · exact h
      · exact hs y hy
      · exact hc y hy
    · intro h
      exact ⟨h _ (.inl rfl), fun y hy => h y (.inr (.inl hy)), fun y hy => h y (.inr (.inr hy))⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_subtree_eqv_existential]
theorem existsSubtree_eqv_existential (p : TBranch X → Prop) (tr : Tree X) :
    ExistsSubtree p tr ↔ ∃ y : TBranch X, ExistsSubtree (Eq y) tr ∧ p y := by
  induction tr with
  | empty => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => h⟩
  | branch x s c ihs ihc =>
    rw [ExistsSubtree_branch, ihs, ihc]
    simp only [ExistsSubtree_branch]
    constructor
    · rintro (h|⟨y, hy, h⟩|⟨y, hy, h⟩)
      · exact ⟨((x, s), c), .inl rfl, h⟩
      · exact ⟨y, .inr (.inl hy), h⟩
      · exact ⟨y, .inr (.inr hy), h⟩
    · rintro ⟨y, rfl|hy|hy, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨y, hy, h⟩)
      · exact .inr (.inr ⟨y, hy, h⟩)

theorem EveryNode_branch (p : X → Prop) (x : X) (s c : Tree X) :
    EveryNode p (.branch x s c) ↔ p x ∧ EveryNode p s ∧ EveryNode p c := Iff.rfl

theorem ExistsNode_branch (p : X → Prop) (x : X) (s c : Tree X) :
    ExistsNode p (.branch x s c) ↔ p x ∨ ExistsNode p s ∨ ExistsNode p c := Iff.rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_node_iff_exists_root]
theorem existsNode_iff_exists_root (p : X → Prop) (tr : Tree X) :
    ExistsNode p tr ↔ ExistsSubtree (p ∘ root) tr := by
  induction tr <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_node_iff_every_root]
theorem everyNode_iff_every_root (p : X → Prop) (tr : Tree X) :
    EveryNode p tr ↔ EverySubtree (p ∘ root) tr := by
  induction tr <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_node_eqv_universal]
theorem everyNode_eqv_universal (p : X → Prop) (tr : Tree X) :
    EveryNode p tr ↔ ∀ y : X, ExistsNode (Eq y) tr → p y := by
  induction tr with
  | empty => exact ⟨fun _ _ h => False.elim h, fun _ => trivial⟩
  | branch x s c ihs ihc =>
    simp only [EveryNode_branch, ExistsNode_branch, ihs, ihc]
    constructor
    · rintro ⟨h, hs, hc⟩ y (rfl|hy|hy)
      · exact h
      · exact hs y hy
      · exact hc y hy
    · intro h
      exact ⟨h _ (.inl rfl), fun y hy => h y (.inr (.inl hy)), fun y hy => h y (.inr (.inr hy))⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_node_eqv_existential]
theorem existsNode_eqv_existential (p : X → Prop) (tr : Tree X) :
    ExistsNode p tr ↔ ∃ y : X, ExistsNode (Eq y) tr ∧ p y := by
  induction tr with
  | empty => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => h⟩
  | branch x s c ihs ihc =>
    rw [ExistsNode_branch, ihs, ihc]
    simp only [ExistsNode_branch]
    constructor
    · rintro (h|⟨y, hy, h⟩|⟨y, hy, h⟩)
      · exact ⟨x, .inl rfl, h⟩
      · exact ⟨y, .inr (.inl hy), h⟩
      · exact ⟨y, .inr (.inr hy), h⟩
    · rintro ⟨y, rfl|hy|hy, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨y, hy, h⟩)
      · exact .inr (.inr ⟨y, hy, h⟩)

theorem foldNodes_branch {Z : Type w} (unit : Z) (combine : X → Z → Z → Z) (x : X)
    (s c : Tree X) : foldNodes unit combine (.branch x s c) =
      combine x (foldNodes unit combine s) (foldNodes unit combine c) := rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.tree_permute_fold_map]
theorem tree_permute_fold_map {Z : Type w} (tr : Tree X) (unit : Z) (combine : Y → Z → Z → Z)
    (fn : X → Y) : foldNodes unit combine (mapNodes fn tr) =
      foldNodes unit (fun x s c => combine (fn x) s c) tr := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch, foldNodes_branch, foldNodes_branch, ihs, ihc]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_node_map]
theorem everyNode_map (tr : Tree X) (fn : X → Y) (p : Y → Prop) :
    EveryNode p (mapNodes fn tr) ↔ EveryNode (p ∘ fn) tr := by
  unfold EveryNode
  rw [tree_permute_fold_map]
  rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_node_map]
theorem existsNode_map (tr : Tree X) (fn : X → Y) (p : Y → Prop) :
    ExistsNode p (mapNodes fn tr) ↔ ExistsNode (p ∘ fn) tr := by
  unfold ExistsNode
  rw [tree_permute_fold_map]
  rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_not_eqv_not_exists]
theorem every_not_eqv_not_exists (p : X → Prop) (tr : Tree X) :
    EveryNode (Not ∘ p) tr ↔ ¬ ExistsNode p tr := by
  constructor
  · intro hn he
    induction tr with
    | empty => exact he
    | branch x s c ihs ihc =>
      obtain ⟨h, hs, hc⟩ := (EveryNode_branch ..).mp hn
      rcases (ExistsNode_branch ..).mp he with hx|h₁|h₂
      · exact h hx
      · exact ihs hs h₁
      · exact ihc hc h₂
  · intro h
    induction tr with
    | empty => trivial
    | branch x s c ihs ihc =>
      rw [ExistsNode_branch] at h
      rw [EveryNode_branch]
      exact ⟨fun hx => h (.inl hx), ihs (fun hs => h (.inr (.inl hs))),
        ihc (fun hc => h (.inr (.inr hc)))⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.insert_true_preserves_every]
theorem insert_true_preserves_every (tr : Tree X) (ins : X) (search p : X → Prop)
    [DecidablePred search] (hp : p ins) :
    EveryNode p tr ↔ EveryNode p (insertChildAt tr ins search) := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [EveryNode_branch, insertChildAt]
    split
    · rw [EveryNode_branch, EveryNode_branch]
      exact ⟨fun ⟨h, hs, hc⟩ => ⟨h, ihs.mp hs, hp, ihc.mp hc, trivial⟩,
        fun ⟨h, hs, _, hc, _⟩ => ⟨h, ihs.mpr hs, ihc.mpr hc⟩⟩
    · rw [EveryNode_branch, ihs, ihc]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.insert_never_unchanged]
theorem insert_never_unchanged (tr : Tree X) (ins : X) (search _prop : X → Prop)
    [DecidablePred search] (h : EveryNode (Not ∘ search) tr) : insertChildAt tr ins search = tr := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    obtain ⟨hx, hs, hc⟩ := (EveryNode_branch ..).mp h
    rw [insertChildAt, ite_eq_right (show ¬search x from hx), ihs hs, ihc hc]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.insert_preserves_exists]
theorem insert_preserves_exists (ins : X) (tr : Tree X) (search p : X → Prop)
    [DecidablePred search] (h : ExistsNode p tr) : ExistsNode p (insertChildAt tr ins search) := by
  induction tr with
  | empty => exact h
  | branch x s c ihs ihc =>
    rw [ExistsNode_branch] at h
    simp only [insertChildAt]
    split <;> simp only [ExistsNode_branch] <;> rcases h with hx|hs|hc
    · exact .inl hx
    · exact .inr (.inl (ihs hs))
    · exact .inr (.inr (.inr (.inl (ihc hc))))
    · exact .inl hx
    · exact .inr (.inl (ihs hs))
    · exact .inr (.inr (ihc hc))

theorem ExistsSibling_branch (p : X → Prop) (x : X) (s c : Tree X) :
    ExistsSibling p (.branch x s c) ↔ p x ∨ ExistsSibling p s := Iff.rfl

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_sibling_insert]
theorem existsSibling_insert (ins : X) (tr : Tree X) (search p : X → Prop) [DecidablePred search] :
    ExistsSibling p tr ↔ ExistsSibling p (insertChildAt tr ins search) := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    simp only [insertChildAt]
    split <;> rw [ExistsSibling_branch, ExistsSibling_branch, ihs]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.insert_false_infer_exists]
theorem insert_false_infer_exists (ins : X) (tr : Tree X) (search p : X → Prop)
    [DecidablePred search] (hn : ¬ p ins) (h : ExistsNode p (insertChildAt tr ins search)) :
    ExistsNode p tr := by
  induction tr with
  | empty => exact h
  | branch x s c ihs ihc =>
    simp only [insertChildAt] at h
    rw [ExistsNode_branch]
    split at h <;> simp only [ExistsNode_branch] at h
    · rcases h with hx|hs|hi|hc|he
      · exact .inl hx
      · exact .inr (.inl (ihs hs))
      · exact False.elim (hn hi)
      · exact .inr (.inr (ihc hc))
      · exact False.elim he
    · exact h.imp id (Or.imp ihs ihc)

@[rocq_alias simuliris.tree_borrows.tree_lemmas.insert_true_produces_exists]
theorem insert_true_produces_exists (ins : X) (tr : Tree X) (search p : X → Prop)
    [DecidablePred search] (hp : p ins) (h : ExistsNode search tr) :
    ExistsNode p (insertChildAt tr ins search) := by
  induction tr with
  | empty => exact False.elim h
  | branch x s c ihs ihc =>
    rw [insertChildAt]
    split
    · simp only [ExistsNode_branch]
      exact .inr (.inr (.inl hp))
    · rw [ExistsNode_branch]
      rcases (ExistsNode_branch ..).mp h with hx|hs|hc
      · contradiction
      · exact .inr (.inl (ihs hs))
      · exact .inr (.inr (ihc hc))

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_insert_requires_parent]
theorem exists_insert_requires_parent (ins : X) (search p : X → Prop) [DecidablePred search]
    (tr : Tree X) (ha : EveryNode (Not ∘ p) tr) (he : ExistsNode p (insertChildAt tr ins search)) :
    ExistsNode search tr := by
  induction tr with
  | empty => exact False.elim he
  | branch x s c ihs ihc =>
    obtain ⟨hx, hs, hc⟩ := (EveryNode_branch ..).mp ha
    rw [ExistsNode_branch]
    rw [insertChildAt] at he
    split at he
    · exact .inl (by assumption)
    · rcases (ExistsNode_branch ..).mp he with h|h|h
      · exact False.elim (hx h)
      · exact .inr (.inl (ihs hs h))
      · exact .inr (.inr (ihc hc h))

@[rocq_alias simuliris.tree_borrows.tree_lemmas.remove_false_preserves_exists]
theorem remove_false_preserves_exists (ins : X) (search p : X → Prop) [DecidablePred search]
    (hn : ¬ p ins) (tr : Tree X) (h : ExistsNode p (insertChildAt tr ins search)) :
    ExistsNode p tr := by
  induction tr with
  | empty => exact h
  | branch x s c ihs ihc =>
    simp only [insertChildAt] at h
    rw [ExistsNode_branch]
    split at h <;> simp only [ExistsNode_branch] at h
    · rcases h with hx|hs|hi|hc|he
      · exact .inl hx
      · exact .inr (.inl (ihs hs))
      · exact False.elim (hn hi)
      · exact .inr (.inr (ihc hc))
      · exact False.elim he
    · exact h.imp id (Or.imp ihs ihc)

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_subtree_transitive]
theorem existsSubtree_transitive (T : Type u) (br : TBranch T) (p : TBranch T → Prop) (tr : Tree T)
    (h : ExistsSubtree (Eq br) tr) (hp : ExistsSubtree p (ofBranch br)) : ExistsSubtree p tr := by
  induction tr with
  | empty => exact h
  | branch x s c ihs ihc =>
    rw [ExistsSubtree_branch]
    rcases (ExistsSubtree_branch ..).mp h with he|hs|hc
    · subst br
      exact hp
    · exact .inr (.inl (ihs hs))
    · exact .inr (.inr (ihc hc))

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_subtree_transitive]
theorem everySubtree_transitive (T : Type u) (br : TBranch T) (p : TBranch T → Prop) (tr : Tree T)
    (h : EverySubtree (Eq br) tr) (hp : EverySubtree p (ofBranch br)) : EverySubtree p tr := by
  induction tr with
  | empty => trivial
  | branch x s c ihs ihc =>
    obtain ⟨he, _, _⟩ := (EverySubtree_branch ..).mp h
    subst br
    obtain ⟨hx, hs, hc⟩ := (EverySubtree_branch ..).mp hp
    exact ⟨hx, hs, hc⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_node_transitive]
theorem existsNode_transitive (T : Type u) (br : TBranch T) (p : T → Prop) (tr : Tree T)
    (h : ExistsSubtree (Eq br) tr) (hp : ExistsNode p (ofBranch br)) : ExistsNode p tr := by
  rw [existsNode_iff_exists_root] at hp ⊢
  exact existsSubtree_transitive T br _ tr h hp

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_project_exists]
theorem join_project_exists (tr : Tree (Option X)) (p : X → Prop) (tr' : Tree X)
    (h : joinNodes tr = some tr') :
    ExistsNode p tr' ↔ ExistsNode (fun x => ∃ v, x = some v ∧ p v) tr := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch x s c ihs ihc =>
    rw [joinNodes] at h
    option step in h as y : hx
    option step in h as s' : hs
    option step in h as c' : hc
    cases h
    rw [ExistsNode_branch, ExistsNode_branch, ← ihs s' hs, ← ihc c' hc]
    constructor
    · exact Or.imp_left (fun hy => ⟨y, hx, hy⟩)
    · apply Or.imp_left
      rintro ⟨v, hv, hp⟩
      cases Option.some.inj (hx.symm.trans hv)
      exact hp

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_project_every]
theorem join_project_every (tr : Tree (Option X)) (p : X → Prop) (tr' : Tree X)
    (h : joinNodes tr = some tr') :
    EveryNode p tr' ↔ EveryNode (fun x => ∃ v, x = some v ∧ p v) tr := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch x s c ihs ihc =>
    rw [joinNodes] at h
    option step in h as y : hx
    option step in h as s' : hs
    option step in h as c' : hc
    cases h
    rw [EveryNode_branch, EveryNode_branch, ← ihs s' hs, ← ihc c' hc]
    constructor
    · exact fun ⟨hy, h₁, h₂⟩ => ⟨⟨y, hx, hy⟩, h₁, h₂⟩
    · rintro ⟨⟨v, hv, hp⟩, h₁, h₂⟩
      cases Option.some.inj (hx.symm.trans hv)
      exact ⟨hp, h₁, h₂⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.destruct_joined]
theorem destruct_joined (data : Option X) (s c : Tree (Option X)) (tr' : Tree X)
    (h : joinNodes (.branch data s c) = some tr') :
    ∃ d s' c', tr' = .branch d s' c' ∧ data = some d ∧
      joinNodes s = some s' ∧ joinNodes c = some c' := by
  rw [joinNodes] at h
  option step in h as d : hd
  option step in h as s' : hs
  option step in h as c' : hc
  cases h
  exact ⟨d, s', c', rfl, hd, hs, hc⟩

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_node_increasing]
theorem existsNode_increasing (p q : X → Prop) (tr : Tree X)
    (hp : ExistsNode p tr) (hi : EveryNode (fun x => p x → q x) tr) : ExistsNode q tr := by
  induction tr with
  | empty => exact hp
  | branch x s c ihs ihc =>
    obtain ⟨h, hs, hc⟩ := (EveryNode_branch ..).mp hi
    rw [ExistsNode_branch]
    rcases (ExistsNode_branch ..).mp hp with hx|h₁|h₂
    · exact .inl (h hx)
    · exact .inr (.inl (ihs h₁ hs))
    · exact .inr (.inr (ihc h₂ hc))

@[rocq_alias simuliris.tree_borrows.tree_lemmas.every_node_increasing]
theorem everyNode_increasing (p q : X → Prop) (tr : Tree X)
    (hp : EveryNode p tr) (hi : EveryNode (fun x => p x → q x) tr) : EveryNode q tr := by
  rw [everyNode_eqv_universal] at hp hi ⊢
  exact fun x hx => hi x hx (hp x hx)

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_map_preserves_exists]
theorem join_map_preserves_exists (tr tr' : Tree X) (p : X → Prop) (fn : X → Option X)
    (hp : ∀ x y, fn x = some y → (p x ↔ p y)) (h : joinNodes (mapNodes fn tr) = some tr') :
    ExistsNode p tr ↔ ExistsNode p tr' := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch] at h
    obtain ⟨y, s', c', rfl, hx, hs, hc⟩ := destruct_joined _ _ _ _ h
    rw [ExistsNode_branch, ExistsNode_branch, ihs s' hs, ihc c' hc, hp x y hx]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.join_map_preserves_exists_sibling]
theorem join_map_preserves_exists_sibling (tr tr' : Tree X) (p : X → Prop) (fn : X → Option X)
    (hp : ∀ x y, fn x = some y → (p x ↔ p y)) (h : joinNodes (mapNodes fn tr) = some tr') :
    ExistsSibling p tr ↔ ExistsSibling p tr' := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch x s c ihs ihc =>
    rw [mapNodes_branch] at h
    obtain ⟨y, s', c', rfl, hx, hs, hc⟩ := destruct_joined _ _ _ _ h
    rw [ExistsSibling_branch, ExistsSibling_branch, ihs s' hs, hp x y hx]

@[rocq_alias simuliris.tree_borrows.tree_lemmas.exists_sibling_exists_node]
theorem existsSibling_existsNode (tr : Tree X) (p : X → Prop) (h : ExistsSibling p tr) :
    ExistsNode p tr := by
  induction tr with
  | empty => exact h
  | branch x s c ihs ihc =>
    rw [ExistsNode_branch]
    exact ((ExistsSibling_branch ..).mp h).imp_right fun hs => .inl (ihs hs)

@[rocq_alias simuliris.tree_borrows.tree_lemmas.fold_immediate_children_at_count]
theorem foldImmediateChildrenAt_count (p : X → Bool) (ini : Y) (fn : X → Y → Y) (tr : Tree X) :
    (foldImmediateChildrenAt p ini fn tr).length = countNodes p tr := by
  induction tr with
  | empty => rfl
  | branch x s c ihs ihc =>
    rw [foldImmediateChildrenAt, List.length_append, List.length_append, ihs, ihc]
    unfold countNodes
    rw [foldNodes_branch, Nat.add_assoc]
    cases p x <;> rfl

end Simuliris.TreeBorrows
