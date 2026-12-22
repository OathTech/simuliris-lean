/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/tree.v at 669e5f6.
-/
module

public import Iris.Init

/-! Tilted trees with a sibling and a child at each branch. -/

@[expose] public section

namespace Simuliris.TreeBorrows

universe u v

@[rocq_alias simuliris.tree_borrows.tree.option_bind_inv]
theorem option_bind_inv {A : Type u} {B : Type v} (f : A → Option B) (x : Option A) (y : B)
    (h : x.bind f = some y) : ∃ k, x = some k ∧ f k = some y := by
  cases x with
  | none => contradiction
  | some k => exact ⟨k, rfl, h⟩

/-- The two subtrees point to the next sibling and the first child, respectively. -/
@[rocq_alias simuliris.tree_borrows.tree.tree]
inductive Tree (X : Type u) where
  | empty
  | branch (data : X) (sibling child : Tree X)

attribute [rocq_alias simuliris.tree_borrows.tree.empty] Tree.empty
attribute [rocq_alias simuliris.tree_borrows.tree.branch] Tree.branch

@[rocq_alias simuliris.tree_borrows.tree.tbranch]
abbrev TBranch (X : Type u) := (X × Tree X) × Tree X

variable {X : Type u} {Y : Type v}

@[rocq_alias simuliris.tree_borrows.tree.of_branch]
def ofBranch (br : TBranch X) : Tree X := .branch br.1.1 br.1.2 br.2

@[rocq_alias simuliris.tree_borrows.tree.root]
def root (br : TBranch X) : X := br.1.1

@[rocq_alias simuliris.tree_borrows.tree.fold_subtrees]
def foldSubtrees (unit : Y) (combine : TBranch X → Y → Y → Y) : Tree X → Y
  | .empty => unit
  | .branch data sibling child =>
    combine ((data, sibling), child) (foldSubtrees unit combine sibling) (foldSubtrees unit combine child)

@[rocq_alias simuliris.tree_borrows.tree.fold_nodes]
def foldNodes (unit : Y) (combine : X → Y → Y → Y) : Tree X → Y :=
  foldSubtrees unit fun subtree sibling child => combine (root subtree) sibling child

@[rocq_alias simuliris.tree_borrows.tree.map_nodes]
def mapNodes (fn : X → Y) : Tree X → Tree Y :=
  foldNodes .empty (Tree.branch ∘ fn)

@[rocq_alias simuliris.tree_borrows.tree.join_nodes]
def joinNodes : Tree (Option X) → Option (Tree X)
  | .empty => some .empty
  | .branch data sibling child =>
    data.bind fun d => (joinNodes sibling).bind fun s =>
      (joinNodes child).bind fun c => some (.branch d s c)

@[rocq_alias simuliris.tree_borrows.tree.every_subtree]
def EverySubtree (prop : TBranch X → Prop) (tr : Tree X) : Prop :=
  foldSubtrees True (fun x s c => prop x ∧ s ∧ c) tr

@[rocq_alias simuliris.tree_borrows.tree.every_subtree_dec]
instance everySubtreeDec (prop : TBranch X → Prop) (tr : Tree X) [DecidablePred prop] :
    Decidable (EverySubtree prop tr) :=
  match tr with
  | .empty => inferInstanceAs (Decidable True)
  | .branch x s c =>
    letI : Decidable (EverySubtree prop s) := everySubtreeDec prop s
    letI : Decidable (EverySubtree prop c) := everySubtreeDec prop c
    inferInstanceAs (Decidable (prop ((x, s), c) ∧ EverySubtree prop s ∧ EverySubtree prop c))

@[rocq_alias simuliris.tree_borrows.tree.exists_subtree]
def ExistsSubtree (prop : TBranch X → Prop) (tr : Tree X) : Prop :=
  foldSubtrees False (fun x s c => prop x ∨ s ∨ c) tr

@[rocq_alias simuliris.tree_borrows.tree.exists_subtree_dec]
instance existsSubtreeDec (prop : TBranch X → Prop) (tr : Tree X) [DecidablePred prop] :
    Decidable (ExistsSubtree prop tr) :=
  match tr with
  | .empty => inferInstanceAs (Decidable False)
  | .branch x s c =>
    letI : Decidable (ExistsSubtree prop s) := existsSubtreeDec prop s
    letI : Decidable (ExistsSubtree prop c) := existsSubtreeDec prop c
    inferInstanceAs (Decidable (prop ((x, s), c) ∨ ExistsSubtree prop s ∨ ExistsSubtree prop c))

@[rocq_alias simuliris.tree_borrows.tree.every_node]
def EveryNode (prop : X → Prop) (tr : Tree X) : Prop :=
  foldNodes True (fun x s c => prop x ∧ s ∧ c) tr

@[rocq_alias simuliris.tree_borrows.tree.every_node_dec]
instance everyNodeDec (prop : X → Prop) (tr : Tree X) [DecidablePred prop] :
    Decidable (EveryNode prop tr) :=
  match tr with
  | .empty => inferInstanceAs (Decidable True)
  | .branch x s c =>
    letI : Decidable (EveryNode prop s) := everyNodeDec prop s
    letI : Decidable (EveryNode prop c) := everyNodeDec prop c
    inferInstanceAs (Decidable (prop x ∧ EveryNode prop s ∧ EveryNode prop c))

@[rocq_alias simuliris.tree_borrows.tree.exists_node]
def ExistsNode (prop : X → Prop) (tr : Tree X) : Prop :=
  foldNodes False (fun x s c => prop x ∨ s ∨ c) tr

@[rocq_alias simuliris.tree_borrows.tree.exists_node_dec]
instance existsNodeDec (prop : X → Prop) (tr : Tree X) [DecidablePred prop] :
    Decidable (ExistsNode prop tr) :=
  match tr with
  | .empty => inferInstanceAs (Decidable False)
  | .branch x s c =>
    letI : Decidable (ExistsNode prop s) := existsNodeDec prop s
    letI : Decidable (ExistsNode prop c) := existsNodeDec prop c
    inferInstanceAs (Decidable (prop x ∨ ExistsNode prop s ∨ ExistsNode prop c))

@[rocq_alias simuliris.tree_borrows.tree.count_nodes]
def countNodes (prop : X → Bool) : Tree X → Nat :=
  foldNodes 0 fun data s c => (if prop data then 1 else 0) + s + c

@[rocq_alias simuliris.tree_borrows.tree.exists_strict_child]
def ExistsStrictChild (prop : X → Prop) (tr : TBranch X) : Prop := ExistsNode prop tr.2

@[rocq_alias simuliris.tree_borrows.tree.exists_strict_child_dec]
instance existsStrictChildDec (prop : X → Prop) (tr : TBranch X) [DecidablePred prop] :
    Decidable (ExistsStrictChild prop tr) := existsNodeDec prop tr.2

@[rocq_alias simuliris.tree_borrows.tree.empty_children]
def EmptyChildren (tr : TBranch X) : Prop := tr.2 = .empty

/-- Insert at every match, with the old child as the new child's sibling. -/
@[rocq_alias simuliris.tree_borrows.tree.insert_child_at]
def insertChildAt (tr : Tree X) (ins : X) (search : X → Prop) [DecidablePred search] : Tree X :=
  match tr with
  | .empty => .empty
  | .branch data sibling child =>
    let s := insertChildAt sibling ins search
    let c := insertChildAt child ins search
    if search data then .branch data s (.branch ins c .empty) else .branch data s c

@[rocq_alias simuliris.tree_borrows.tree.fold_siblings]
def foldSiblings (empty : Y) (fn : X → Y → Y) (tr : Tree X) : Y :=
  foldNodes empty (fun this siblings _ => fn this siblings) tr

@[rocq_alias simuliris.tree_borrows.tree.fold_immediate_children_at]
def foldImmediateChildrenAt (prop : X → Bool) (empty : Y) (fn : X → Y → Y) : Tree X → List Y
  | .empty => []
  | .branch x s c =>
    (if prop x then [foldSiblings empty fn c] else []) ++
      (foldImmediateChildrenAt prop empty fn s ++ foldImmediateChildrenAt prop empty fn c)

@[rocq_alias simuliris.tree_borrows.tree.exists_sibling]
def ExistsSibling (prop : X → Prop) : Tree X → Prop :=
  foldSiblings False (fun data s => prop data ∨ s)

@[rocq_alias simuliris.tree_borrows.tree.exists_sibling_dec]
instance existsSiblingDec (prop : X → Prop) (tr : Tree X) [DecidablePred prop] :
    Decidable (ExistsSibling prop tr) :=
  match tr with
  | .empty => inferInstanceAs (Decidable False)
  | .branch x s _ =>
    letI : Decidable (ExistsSibling prop s) := existsSiblingDec prop s
    inferInstanceAs (Decidable (prop x ∨ ExistsSibling prop s))

@[rocq_alias simuliris.tree_borrows.tree.exists_immediate_child]
def ExistsImmediateChild (prop : X → Prop) (tr : TBranch X) : Prop := ExistsSibling prop tr.2

@[rocq_alias simuliris.tree_borrows.tree.exists_immediate_child_dec]
instance existsImmediateChildDec (prop : X → Prop) (tr : TBranch X) [DecidablePred prop] :
    Decidable (ExistsImmediateChild prop tr) := existsSiblingDec prop tr.2

end Simuliris.TreeBorrows
