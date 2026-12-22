/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/read_read_reorder/read_reorder.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.TreeLemmas
public import Simuliris.TreeBorrows.BorLemmas
public import Simuliris.TreeBorrows.StepsPreserve
public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.ReadReadReorder.LowLevel
public import Simuliris.TreeBorrows.ReadReadReorder.EquivalenceDef

/-! A four-step sequential equivalence for reordering two adjacent reads. -/

@[expose] public section

namespace Simuliris.TreeBorrows.ReadReadReorder
open BorLang

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.source]
def source (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) : Expr :=
  .let_ (.named x₁) (.copy (.place l₁ tg₁ sz₁))
    (.let_ (.named x₂) (.copy (.place l₂ tg₂ sz₂)) rest)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.target]
def target (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) : Expr :=
  .let_ (.named x₂) (.copy (.place l₂ tg₂ sz₂))
    (.let_ (.named x₁) (.copy (.place l₁ tg₁ sz₁)) rest)

-- The source repeats the context induction from class_instances.v verbatim.
@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.solve_sub_redexes_are_values]
meta def solveSubRedexesAreValues : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    intro K e' he hv
    change Ectx at K
    change _ = fill K e' at he
    cases K with
    | nil => rfl
    | cons ki K =>
      exfalso
      induction K generalizing ki e' with
      | nil =>
        rw [language_to_val_eq] at hv
        cases ki <;> simp only [fill, List.foldl_cons, List.foldl_nil,
          flip, fillItem] at he <;> injection he <;> subst_vars <;>
          first | rw [to_of_result] at hv; contradiction | contradiction | grind only
      | cons ki' K ih =>
        refine ih (fillItem ki e') ?_ ki' he
        rw [language_to_val_eq]
        exact fillItem_no_result _ _ (by rw [← language_to_val_eq]; exact hv))))

scoped elab (priority := high + 1) "solve_sub_redexes_are_values" : tactic => solveSubRedexesAreValues

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.list_destruct_snoc]
theorem list_destruct_snoc {A : Type _} (l : List A) :
    l = [] ∨ ∃ xt xh, l = xh ++ [xt] := by
  rw [← List.reverse_reverse l]
  cases l.reverse with
  | nil => exact .inl rfl
  | cons xt xh => exact .inr ⟨xt, xh.reverse, List.reverse_cons⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.prim_step_let_inv]
theorem prim_step_let_inv (x : Binder) (e es e' : Expr) (P : Prog) (σ σ' : State) (tt : List Expr)
    (hs : PrimStep (Λ := borLang) P (.let_ x e es) σ e' σ' tt) :
    (∃ ev, toVal (Λ := borLang) e = some ev ∧ tt = [] ∧ σ' = σ ∧ e' = subst' x e es) ∨
    ∃ ei', toVal (Λ := borLang) e = none ∧ PrimStep (Λ := borLang) P e σ ei' σ' tt ∧
      e' = .let_ x ei' es := by
  cases hev : toVal (Λ := borLang) e with
  | some ev =>
    have hb : BaseStep P (.let_ x e es) σ e' σ' tt := prim_base_step _ _ _ _ _ _ hs (by
      rw [language_to_val_eq] at hev
      solve_sub_redexes_are_values)
    cases hb with
    | headPure _ _ _ _ hp =>
      cases hp with
      | let_ _ _ _ _ _ he => exact .inl ⟨_, rfl, rfl, rfl, he.symm⟩
    | headImpure _ _ _ _ _ _ _ _ _ _ hm _ => cases hm
  | none =>
    obtain ⟨K, a, b, he, he', hb⟩ := prim_step_inv _ _ _ _ _ _ hs
    change Ectx at K
    change Expr at a b
    change _ = fill K a at he
    change _ = fill K b at he'
    change BaseStep P a σ b σ' tt at hb
    rcases list_destruct_snoc K with rfl | ⟨xt, xh, rfl⟩
    · change Expr.let_ x e es = a at he
      subst a
      cases hb with
      | headPure _ _ _ _ hp =>
        cases hp with
        | let_ _ _ _ _ hv _ =>
          rw [language_to_val_eq] at hev
          rw [hev] at hv
          contradiction
      | headImpure _ _ _ _ _ _ _ _ _ _ hm _ => cases hm
    · subst e'
      rw [fill_app] at he
      cases xt <;> simp only [fill, List.foldl_cons, List.foldl_nil, flip, fillItem] at he <;>
        injection he
      subst_vars
      rw [fill_app]
      exact .inr ⟨fill xh b, rfl, fill_prim_step (Λ := borLang) P xh a σ b σ' tt
        (base_prim_step _ _ _ _ _ _ hb), rfl⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.prim_step_copy_inv]
theorem prim_step_copy_inv (l : Loc) (tg : Tag) (sz : Nat) (P : Prog) (σ : State)
    (e' : Expr) (σ' : State) (tt : List Expr)
    (hs : PrimStep (Λ := borLang) P (.copy (.place l tg sz)) σ e' σ' tt) :
    (∃ v trs', e' = .val v ∧ tt = [] ∧ readMem l sz σ.shp = some v ∧ TreesContain tg σ.strs l.1 ∧
      applyWithinTrees (memoryAccess .read σ.scs tg (l.2, sz)) l.1 σ.strs = some trs' ∧
      sz ≠ 0 ∧ σ' = ⟨σ.shp, trs', σ.scs, σ.snp, σ.snc⟩) ∨
    (∃ v, e' = .val v ∧ tt = [] ∧ readMem l sz σ.shp = some v ∧ sz = 0 ∧ σ' = σ) := by
  have hb : BaseStep P (.copy (.place l tg sz)) σ e' σ' tt :=
    prim_base_step _ _ _ _ _ _ hs (by solve_sub_redexes_are_values)
  cases hb with
  | headPure _ _ _ _ hp => cases hp
  | headImpure _ _ _ _ _ _ _ _ _ _ hm hi =>
    cases hm with
    | copy _ _ _ _ v hr =>
      cases hi with
      | copy _ _ _ _ _ hex ha hn => exact .inl ⟨v, _, rfl, rfl, hr, hex, ha, hn, rfl⟩
      | zeroCopy _ _ _ _ hz => exact .inr ⟨v, rfl, rfl, hr, hz, rfl⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.subst_val_twice_exchange]
theorem subst_val_twice_exchange (e : Expr) (x₁ x₂ : Ident) (v₁ v₂ : Value) (hne : x₁ ≠ x₂) :
    subst x₁ (.val v₁) (subst' (.named x₂) (.val v₂) e) =
      subst x₂ (.val v₂) (subst' (.named x₁) (.val v₁) e) := by
  dsimp only [subst']
  induction e using expr_ind <;> simp only [subst, *] <;> try rfl
  case var y =>
    by_cases h : y = x₁
    · subst y
      simp [hne, subst]
    by_cases h' : y = x₂
    · subst y
      simp [Ne.symm hne, subst]
    simp [h, h', subst]
  case let_ b a e _ ih =>
    split <;> split <;> first | rfl | rw [ih]
  case case_ e el _ hall =>
    congr 1
    induction el with
    | nil => rfl
    | cons a el ih =>
      rw [substList, substList, substList, substList, hall _ List.mem_cons_self,
        ih (fun y hy => hall _ (List.mem_cons_of_mem _ hy))]

-- The same four constructors finish each of the four size cases in the source.
private theorem swapped_steps (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) (P : Prog) (σ : State)
    (v₁ v₂ : Value) (hne : x₁ ≠ x₂)
    (hr₁ : readMem l₁ sz₁ σ.shp = some v₁) (hr₂ : readMem l₂ sz₂ σ.shp = some v₂)
    {trs' : Trees} {cids' : CallIdSet} {nxtp' : Nat} {nxtc' : CallId} {trs₂ : Trees}
    (h₂ : BorStep σ.strs σ.scs σ.snp σ.snc (.copy l₂.1 tg₂ (l₂.2, sz₂) v₂)
      trs' cids' nxtp' nxtc')
    (h₁ : BorStep trs' cids' nxtp' nxtc' (.copy l₁.1 tg₁ (l₁.2, sz₁) v₁)
      trs₂ σ.scs σ.snp σ.snc) :
    NSteps P (target x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest) σ
      (subst x₂ (.val v₂) (subst x₁ (.val v₁) rest)) ⟨σ.shp, trs₂, σ.scs, σ.snp, σ.snc⟩ 4 := by
  have hex := subst_val_twice_exchange rest x₁ x₂ v₁ v₂ hne
  dsimp only [subst'] at hex
  rw [← hex]
  let σ' : State := ⟨σ.shp, trs', cids', nxtp', nxtc'⟩
  let body := Expr.let_ (.named x₁) (.copy (.place l₁ tg₁ sz₁)) rest
  refine ⟨.let_ (.named x₂) (.val v₂) body, σ', ?_, ?_⟩
  · apply fill_prim_step (Λ := borLang) P [.let_ (.named x₂) body]
      (.copy (.place l₂ tg₂ sz₂)) σ (.val v₂) σ' []
    apply base_prim_step
    exact BaseStep.headImpure _ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ hr₂) h₂
  refine ⟨subst x₂ (.val v₂) body, σ', ?_, ?_⟩
  · apply base_prim_step (Λ := borLang)
    exact BaseStep.headPure _ _ _ _ (.let_ _ _ _ _ rfl rfl)
  have hne' : Binder.named x₂ ≠ Binder.named x₁ := fun h => hne (Binder.named.inj h.symm)
  dsimp only [body]
  rw [subst, subst, subst, ite_eq_left hne']
  refine ⟨.let_ (.named x₁) (.val v₁) (subst x₂ (.val v₂) rest),
    ⟨σ.shp, trs₂, σ.scs, σ.snp, σ.snc⟩, ?_, ?_⟩
  · apply fill_prim_step (Λ := borLang) P [.let_ (.named x₁) (subst x₂ (.val v₂) rest)]
      (.copy (.place l₁ tg₁ sz₁)) σ' (.val v₁) _ []
    apply base_prim_step
    exact BaseStep.headImpure _ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ _ hr₁) h₁
  refine ⟨_, _, ?_, rfl, rfl⟩
  apply base_prim_step (Λ := borLang)
  exact BaseStep.headPure _ _ _ _ (.let_ _ _ _ _ rfl rfl)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.read_reorder_onesided]
theorem read_reorder_onesided (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) (P : Prog) (σ : State)
    (_hw : StateWf σ) (hne : x₁ ≠ x₂) :
    IdenticalStatesAfter P (source x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest)
      (target x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest) σ 4 := by
  obtain ⟨blk₁, off₁⟩ := l₁
  obtain ⟨blk₂, off₂⟩ := l₂
  have hne' : Binder.named x₁ ≠ Binder.named x₂ := fun h => hne (Binder.named.inj h)
  intro e₄ σ₄ hsteps
  unfold source at hsteps
  obtain ⟨e₁', σ₁, hs₁, hrest⟩ := hsteps
  rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₁ with ⟨_, he, _⟩ | ⟨e₁, _, hcopy₁, rfl⟩
  · cases he
  rcases prim_step_copy_inv _ _ _ _ _ _ _ _ hcopy₁ with
    ⟨v₁, trs₁, rfl, _, hr₁, ht₁, ha₁, hn₁, rfl⟩ | ⟨v₁, rfl, _, hr₁, hz₁, rfl⟩
  all_goals
    obtain ⟨e₂, σ₂, hs₂, hrest⟩ := hrest
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₂ with ⟨_, _, _, rfl, rfl⟩ | ⟨_, he, _⟩
    case inr => cases he
    dsimp only [subst'] at hrest
    rw [subst, subst, subst, ite_eq_left hne'] at hrest
    obtain ⟨e₃', σ₃, hs₃, hrest⟩ := hrest
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₃ with ⟨_, he, _⟩ | ⟨e₃, _, hcopy₂, rfl⟩
    case inl => cases he
    rcases prim_step_copy_inv _ _ _ _ _ _ _ _ hcopy₂ with
      ⟨v₂, trs₂, rfl, _, hr₂, ht₂, ha₂, hn₂, rfl⟩ | ⟨v₂, rfl, _, hr₂, hz₂, rfl⟩
  all_goals
    obtain ⟨e₄', σ₄', hs₄, rfl, rfl⟩ := hrest
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₄ with ⟨_, _, _, rfl, rfl⟩ | ⟨_, he, _⟩
    case inr => cases he
  · have s₁ : BorStep σ.strs σ.scs σ.snp σ.snc (.copy blk₁ tg₁ (off₁, sz₁) v₁)
        trs₁ σ.scs σ.snp σ.snc := .copy _ _ _ _ _ ht₁ ha₁ hn₁
    have s₂ : BorStep trs₁ σ.scs σ.snp σ.snc (.copy blk₂ tg₂ (off₂, sz₂) v₂)
        trs₂ σ.scs σ.snp σ.snc := .copy _ _ _ _ _ ht₂ ha₂ hn₂
    obtain ⟨_, _, _, _, h₂, h₁⟩ := copyEvt_commutes s₁ s₂
    exact swapped_steps x₁ x₂ (blk₁, off₁) tg₁ sz₁ (blk₂, off₂) tg₂ sz₂ rest P _ v₁ v₂
      hne hr₁ hr₂ h₂ h₁
  · exact swapped_steps x₁ x₂ (blk₁, off₁) tg₁ sz₁ (blk₂, off₂) tg₂ sz₂ rest P _ v₁ v₂
      hne hr₁ hr₂
      (.zeroCopy _ _ _ _ hz₂) (.copy _ _ _ _ _ ht₁ ha₁ hn₁)
  · exact swapped_steps x₁ x₂ (blk₁, off₁) tg₁ sz₁ (blk₂, off₂) tg₂ sz₂ rest P _ v₁ v₂
      hne hr₁ hr₂
      (.copy _ _ _ _ _ ht₂ ha₂ hn₂) (.zeroCopy _ _ _ _ hz₁)
  · exact swapped_steps x₁ x₂ (blk₁, off₁) tg₁ sz₁ (blk₂, off₂) tg₂ sz₂ rest P _ v₁ v₂
      hne hr₁ hr₂
      (.zeroCopy _ _ _ _ hz₂) (.zeroCopy _ _ _ _ hz₁)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.read_example_no_termination]
theorem read_example_no_termination (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) (P : Prog) (σ : State)
    (hne : x₁ ≠ x₂) :
    NoTerminationWithin P (source x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest) σ 4 := by
  have hne' : Binder.named x₁ ≠ Binder.named x₂ := fun h => hne (Binder.named.inj h)
  unfold source
  refine .noTerminationNow _ _ _ rfl ?_
  intro e₁' σ₁ hs₁
  rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₁ with ⟨_, he, _⟩ | ⟨e₁, _, hcopy₁, rfl⟩
  · cases he
  rcases prim_step_copy_inv _ _ _ _ _ _ _ _ hcopy₁ with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
  all_goals
    refine .noTerminationNow _ _ _ rfl ?_
    intro e₂ σ₂ hs₂
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₂ with ⟨_, _, _, rfl, rfl⟩ | ⟨_, he, _⟩
    case inr => cases he
    dsimp only [subst']
    rw [subst, subst, subst, ite_eq_left hne']
    refine .noTerminationNow _ _ _ rfl ?_
    intro e₃' σ₃ hs₃
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₃ with ⟨_, he, _⟩ | ⟨e₃, _, hcopy₂, rfl⟩
    case inl => cases he
    rcases prim_step_copy_inv _ _ _ _ _ _ _ _ hcopy₂ with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
  all_goals
    refine .noTerminationNow _ _ _ rfl ?_
    intro e₄ σ₄ hs₄
    rcases prim_step_let_inv _ _ _ _ _ _ _ _ hs₄ with ⟨_, _, _, rfl, rfl⟩ | ⟨_, he, _⟩
    case inr => cases he
    exact .noStepsLeft _ _

@[rocq_alias simuliris.tree_borrows.read_read_reorder.read_reorder.read_reorder]
theorem read_reorder (x₁ x₂ : Ident) (l₁ : Loc) (tg₁ : Tag) (sz₁ : Nat)
    (l₂ : Loc) (tg₂ : Tag) (sz₂ : Nat) (rest : Expr) (P : Prog) (hne : x₁ ≠ x₂) :
    EventuallyEqual P (source x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest)
      (target x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest) := by
  refine ⟨4, ?_⟩
  intro σ hw
  exact ⟨read_example_no_termination x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest P σ hne,
    read_example_no_termination x₂ x₁ l₂ tg₂ sz₂ l₁ tg₁ sz₁ rest P σ (Ne.symm hne),
    read_reorder_onesided x₁ x₂ l₁ tg₁ sz₁ l₂ tg₂ sz₂ rest P σ hw hne,
    read_reorder_onesided x₂ x₁ l₂ tg₂ sz₂ l₁ tg₁ sz₁ rest P σ hw (Ne.symm hne)⟩

end Simuliris.TreeBorrows.ReadReadReorder
