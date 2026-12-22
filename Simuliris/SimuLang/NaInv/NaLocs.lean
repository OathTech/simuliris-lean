/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/na_locs.v at 669e5f6.
-/
module

public import Iris.Algebra.Frac
public import Simuliris.Std.ProdOrder
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.ClassInstances
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation

/-! Alternative executions used to justify optimizations of non-atomic accesses. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv
open SimpLang GMap Iris

@[rocq_alias simuliris.simulang.na_inv.na_locs.safe_reach_store]
theorem safe_reach_store (Pₛ : SimpLang.Prog) (l : Loc) (v' : Val) (σ : State)
    (o : Order) (Φ : Expr → State → Prop) (ho : o ≠ .na2)
    (h : SafeReach (Λ := simpLang) Pₛ sl(#()) (stateUpdHeap (·.insert l (.read 0, v')) σ) Φ) :
    SafeReach (Λ := simpLang) Pₛ (.store o sl(#l) (.val v')) σ Φ := by
  refine safe_reach_safe_implies (Λ := simpLang) _ _ _ Pₛ _
    (hi := @safe_implies_storeScNa1 o σ _ Pₛ v' ⟨ho⟩) ?_
  rintro ⟨l', v, he, hl⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l'
  cases o with
  | sc => exact safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ (BaseStep.storeSc l v v' σ hl) h
  | na1 =>
    refine safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ (BaseStep.storeNa1 l v v' σ hl) ?_
    refine safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ
      (BaseStep.storeNa2 l v v' _ (by simp [stateUpdHeap])) ?_
    simpa only [stateUpdHeap, insert_insert_same] using h
  | na2 => contradiction

@[rocq_alias simuliris.simulang.na_inv.na_locs.safe_reach_load]
theorem safe_reach_load (Pₛ : SimpLang.Prog) (l : Loc) (v : Val) (σ : State)
    (o : Order) (Φ : Expr → State → Prop) (n : Nat) (ho : o ≠ .na2)
    (hl : σ.heap[l]? = some (.read n, v))
    (h : SafeReach (Λ := simpLang) Pₛ (.val v) σ Φ) :
    SafeReach (Λ := simpLang) Pₛ (.load o sl(#l)) σ Φ := by
  cases o with
  | sc => exact safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ (BaseStep.loadSc l v σ n hl) h
  | na1 =>
    refine safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ (BaseStep.loadNa1 l v σ n hl) ?_
    refine safe_reach_base_step (Λ := simpLang) Pₛ _ _ _ _ Φ
      (BaseStep.loadNa2 l v _ n (by simp [stateUpdHeap])) ?_
    simpa only [stateUpdHeap, insert_insert_same, insert_id hl] using h
  | na2 => contradiction

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_state]
inductive NaLocsState where
  | naExcl
  | naRead (q : Qp)

attribute [rocq_alias simuliris.simulang.na_inv.na_locs.NaExcl] NaLocsState.naExcl
attribute [rocq_alias simuliris.simulang.na_inv.na_locs.NaRead] NaLocsState.naRead
open NaLocsState

@[rocq_alias simuliris.simulang.na_inv.na_locs.is_not_naexcl]
def IsNotNaexcl : Option (Loc × NaLocsState) → Prop
  | some (_, .naExcl) => False
  | _ => True

@[instance, rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_state_eq_dec]
opaque instDecidableEqNaLocsState : DecidableEq NaLocsState := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.simulang.na_inv.na_locs.is_not_naexcl_dec]
opaque isNotNaexclDec (ns : Option (Loc × NaLocsState)) : Decidable (IsNotNaexcl ns) := by
  rcases ns with _ | ⟨_, _ | _⟩ <;> unfold IsNotNaexcl <;> infer_instance

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs]
def combineNaLocs (a b : Option (Option NaLocsState)) : Option (Option NaLocsState) :=
  match a, b with
  | none, _ => none
  | some none, _ => b
  | some (some .naExcl), some none => some (some .naExcl)
  | some (some .naExcl), some _ => none
  | some (some (.naRead q)), some none => some (some (.naRead q))
  | some (some (.naRead _)), some (some .naExcl) => none
  | some (some (.naRead q₁)), some (some (.naRead q₂)) => some (some (.naRead (q₁ + q₂)))
  | _, none => none

local notation "Col" => GMap Loc (Loc × NaLocsState)
local notation "Cols" => List Col

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list]
def combineNaLocsList (cols : Cols) (l : Loc) : Option (Option NaLocsState) :=
  match cols with
  | [] => some none
  | col :: rest => combineNaLocs (some (Prod.snd <$> col[l]?)) (combineNaLocsList rest l)

section CombineNaLocs

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_commute]
instance combineNaLocs_commute : Std.Commutative combineNaLocs where
  comm a b := by
    rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;> try rfl
    exact congrArg (fun q => some (some (naRead q))) (Subtype.ext (Rat.add_comm a.val b.val))

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_assoc]
instance combineNaLocs_assoc : Std.Associative combineNaLocs where
  assoc a b c := by
    rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;>
      rcases c with _ | (_ | (_ | c)) <;> try rfl
    exact congrArg (fun q => some (some (naRead q))) (Subtype.ext (Rat.add_assoc a.val b.val c.val))

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_None]
theorem combineNaLocsList_none (cols : Cols) (l : Loc)
    (h : ∀ (π : Nat) (col : Col), cols[π]? = some col → col[l]? = none) :
    combineNaLocsList cols l = some none := by
  induction cols with
  | nil => rfl
  | cons col cols ih =>
    rw [combineNaLocsList, h 0 col rfl, ih (fun π c hc => h (π + 1) c hc)]
    rfl

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_not_excl]
theorem combineNaLocsList_not_excl (cols : Cols) (l : Loc)
    (h : ∀ (π : Nat) (col : Col), cols[π]? = some col → IsNotNaexcl col[l]?) :
    ∃ q, combineNaLocsList cols l = some (naRead <$> q) := by
  induction cols with
  | nil => exact ⟨none, rfl⟩
  | cons col cols ih =>
    obtain ⟨q, hq⟩ := ih (fun π c hc => h (π + 1) c hc)
    rw [combineNaLocsList, hq]
    match he : col[l]? with
    | some (_, .naExcl) =>
      have hh := h 0 col rfl
      rw [he] at hh
      contradiction
    | some (_, .naRead r) =>
      cases q with
      | none => exact ⟨some r, rfl⟩
      | some t => exact ⟨some (r + t), rfl⟩
    | none => exact ⟨q, rfl⟩

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_single]
theorem combineNaLocsList_single (cols : Cols) (col : Col) (l : Loc) (π : Nat)
    (hc : cols[π]? = some col)
    (h : ∀ π' col', π' ≠ π → cols[π']? = some col' → col'[l]? = none) :
    combineNaLocsList cols l = some (Prod.snd <$> col[l]?) := by
  induction cols generalizing π with
  | nil => simp at hc
  | cons c cs ih =>
    cases π with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      rw [combineNaLocsList, combineNaLocsList_none cs l (fun π d => h (π + 1) d (by omega))]
      exact (combineNaLocs_commute.comm _ _).trans rfl
    | succ π =>
      rw [combineNaLocsList, h 0 c (by omega) rfl, ih π hc (fun i d hn => h (i + 1) d (by omega))]
      rfl

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_single_not_excl]
theorem combineNaLocsList_single_not_excl (cols : Cols) (col : Col) (l : Loc) (π : Nat)
    (hc : cols[π]? = some col)
    (h : ∀ π' col', π' ≠ π → cols[π']? = some col' → IsNotNaexcl col'[l]?) :
    ∃ q, combineNaLocsList cols l =
      combineNaLocs (some (Prod.snd <$> col[l]?)) (some (naRead <$> q)) := by
  induction π generalizing cols with
  | zero =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      obtain ⟨q, hq⟩ := combineNaLocsList_not_excl cs l (fun i d => h (i + 1) d (by omega))
      exact ⟨q, by rw [combineNaLocsList, hq]⟩
  | succ π ih =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      obtain ⟨q, hq⟩ := ih cs hc (fun i d hn => h (i + 1) d (by omega))
      rw [combineNaLocsList, hq, ← combineNaLocs_assoc.assoc,
        combineNaLocs_commute.comm (some (Prod.snd <$> c[l]?)), combineNaLocs_assoc.assoc]
      match he : c[l]? with
      | some (_, .naExcl) =>
        have hh := h 0 c (by omega) rfl
        rw [he] at hh
        contradiction
      | some (_, .naRead r) =>
        cases q with
        | none => exact ⟨some r, rfl⟩
        | some t => exact ⟨some (r + t), rfl⟩
      | none => exact ⟨q, rfl⟩

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_partial_alter]
theorem combineNaLocsList_partial_alter (cols : Cols) (l : Loc) (π : Nat)
    (f : Option (Loc × NaLocsState) → Option (Loc × NaLocsState)) (col : Col)
    (hc : cols[π]? = some col) :
    combineNaLocs (some (Prod.snd <$> f col[l]?)) (combineNaLocsList cols l) =
      combineNaLocs (some (Prod.snd <$> col[l]?))
        (combineNaLocsList (cols.set π (col.alter l f)) l) := by
  induction π generalizing cols with
  | zero =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      rw [List.set_cons_zero, combineNaLocsList, combineNaLocsList,
        Std.ExtTreeMap.getElem?_alter_self, ← combineNaLocs_assoc.assoc,
        combineNaLocs_commute.comm (some (Prod.snd <$> f col[l]?)), combineNaLocs_assoc.assoc]
  | succ π ih =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      rw [List.set_cons_succ, combineNaLocsList, combineNaLocsList,
        ← combineNaLocs_assoc.assoc, combineNaLocs_commute.comm (some (Prod.snd <$> f col[l]?)),
        combineNaLocs_assoc.assoc, ih cs hc, ← combineNaLocs_assoc.assoc,
        combineNaLocs_commute.comm (some (Prod.snd <$> c[l]?)), combineNaLocs_assoc.assoc]

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_insert]
theorem combineNaLocsList_insert (cols : Cols) (l : Loc) (π : Nat) (p : Loc)
    (w : NaLocsState) (col : Col) (hl : col[l]? = none) (hc : cols[π]? = some col) :
    combineNaLocsList (cols.set π (col.insert l (p, w))) l =
      combineNaLocs (some (some w)) (combineNaLocsList cols l) := by
  have h := combineNaLocsList_partial_alter cols l π (fun _ => some (p, w)) col hc
  have ha : col.alter l (fun _ => some (p, w)) = col.insert l (p, w) :=
    partialMap_insert col l (p, w)
  rw [hl, ha] at h
  exact h.symm

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_delete]
theorem combineNaLocsList_delete (cols : Cols) (l : Loc) (π : Nat) (p : Loc)
    (w : NaLocsState) (col : Col) (hl : col[l]? = some (p, w)) (hc : cols[π]? = some col) :
    combineNaLocsList cols l = combineNaLocs (some (some w))
      (combineNaLocsList (cols.set π (col.erase l)) l) := by
  have h := combineNaLocsList_partial_alter cols l π (fun _ => none) col hc
  have ha : col.alter l (fun _ => none) = col.erase l := partialMap_delete col l
  rw [hl, ha] at h
  exact h

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_partial_alter_ne]
theorem combineNaLocsList_partial_alter_ne (cols : Cols) (l l' : Loc) (π : Nat)
    (f : Option (Loc × NaLocsState) → Option (Loc × NaLocsState)) (col : Col)
    (hne : l ≠ l') (hc : cols[π]? = some col) :
    combineNaLocsList (cols.set π (col.alter l' f)) l = combineNaLocsList cols l := by
  induction π generalizing cols with
  | zero =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      rw [List.set_cons_zero, combineNaLocsList, combineNaLocsList,
        Std.ExtTreeMap.getElem?_alter, ite_eq_right (mt Std.LawfulEqOrd.compare_eq_iff_eq.mp hne.symm)]
  | succ π ih =>
    cases cols with
    | nil => simp at hc
    | cons c cs =>
      rw [List.set_cons_succ, combineNaLocsList, combineNaLocsList, ih cs hc]

@[rocq_alias simuliris.simulang.na_inv.na_locs.combine_na_locs_list_snoc_empty]
theorem combineNaLocsList_snoc_empty (cols : Cols) (l : Loc) :
    combineNaLocsList (cols ++ [∅]) l = combineNaLocsList cols l := by
  induction cols with
  | nil => simp [combineNaLocsList, combineNaLocs]
  | cons c cs ih => rw [List.cons_append, combineNaLocsList, combineNaLocsList, ih]

end CombineNaLocs

@[rocq_alias simuliris.simulang.na_inv.na_locs.alloc_rel_pred]
def AllocRelPred (cols : Cols) (lₛ : Loc) (q : Option Qp) : Prop :=
  match combineNaLocsList cols lₛ with
  | none => False
  | some (some .naExcl) => q = none
  | some (some (.naRead q₁)) =>
    match q with
    | some q₂ => q₁ + q₂ = 1
    | none => False
  | some none => q = some 1

@[rocq_alias simuliris.simulang.na_inv.na_locs.heap_agree]
def HeapAgree (σ₁ σ₂ : Heap) (ls : GSet Loc) : Prop :=
  ∀ l v v', l ∉ ls → σ₁[l]? = some v → σ₂[l]? = some v' → v = v'

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec]
def NaAltExec (P : SimpLang.Prog) (σ : State) (T : List Expr) (p : Loc) (π : ThreadId)
    (ns : NaLocsState) (excls : GSet Loc) : Prop :=
  ∃ (e : Expr) (σ' : State) (K : Ectx),
    PoolSafe (Λ := simpLang) P (T.set π (fill K e)) σ' ∧
    (∀ σ, SafeReach (Λ := simpLang) P e σ (PostInEctx (Λ := simpLang) (fun e' _ =>
      ∃ v' : Val, e' = match ns with
        | .naExcl => Expr.store .na1 sl(#p) (.val v')
        | .naRead _ => Expr.load .na1 sl(#p)))) ∧
    HeapAgree σ.heap σ'.heap excls ∧ HeapWf σ' ∧
    σ'.usedDynBlocks ⊆ σ.usedDynBlocks ∧ σ'.globals = σ.globals

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf]
def NaLocsWf (cols : Cols) (Pₛ : SimpLang.Prog) (σₛ : State) (Tₛ : List Expr) : Prop :=
  ∀ (π : Nat) (col : Col), cols[π]? = some col →
    ∃ lcol : List (Loc × NaLocsState),
      (∀ (pₛ : Loc) pₜ ns, col[pₛ]? = some (pₜ, ns) → (pₛ, ns) ∈ lcol) ∧
      ∀ (pₛ : Loc) ns, (pₛ, ns) ∈ lcol →
        NaAltExec Pₛ σₛ Tₛ pₛ π ns
          (Iris.Std.LawfulSet.ofList ((lcol.filter (fun x => x.2 == naExcl)).map Prod.fst))

section NaAltExec

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_intro]
theorem naAltExec_intro (ns : NaLocsState) (σₛ' : State) (Pₛ : SimpLang.Prog)
    (σₛ : State) (Tₛ : TPool simpLang) (π : ThreadId) (Kₛ : Ectx) (lₛ : Loc) (ls : GSet Loc) (e : Expr)
    (hw : HeapWf σₛ') (hu : σₛ'.usedDynBlocks ⊆ σₛ.usedDynBlocks)
    (hg : σₛ'.globals = σₛ.globals)
    (hh : ∀ l, l ∉ ls → σₛ.heap[l]? = σₛ'.heap[l]?)
    (hsafe : PoolSafe (Λ := simpLang) Pₛ (Tₛ.set π (fill Kₛ e)) σₛ')
    (hr : ∀ σ, SafeReach (Λ := simpLang) Pₛ e σ (PostInEctx (Λ := simpLang) (fun e' _ =>
      ∃ v' : Val, e' = match ns with
        | .naExcl => Expr.store .na1 sl(#lₛ) (.val v')
        | .naRead _ => Expr.load .na1 sl(#lₛ)))) :
    NaAltExec Pₛ σₛ Tₛ lₛ π ns ls := by
  refine ⟨e, σₛ', Kₛ, hsafe, hr, ?_, hw, hu, hg⟩
  intro l v w hn hv hw
  rw [hh l hn, hw] at hv
  exact (Option.some.inj hv).symm

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_mono]
theorem naAltExec_mono (Pₛ : SimpLang.Prog) (σₛ σₛ' : State) (Tₛ Tₛ' : List Expr)
    (π : ThreadId) (lₛ : Loc) (ns : NaLocsState) (ls ls' : GSet Loc)
    (he : NaAltExec Pₛ σₛ' Tₛ' lₛ π ns ls')
    (hh : ∀ σ' : State, HeapWf σ' → σ'.usedDynBlocks ⊆ σₛ'.usedDynBlocks →
      HeapAgree σₛ'.heap σ'.heap ls' → HeapAgree σₛ.heap σ'.heap ls)
    (hu : σₛ'.usedDynBlocks ⊆ σₛ.usedDynBlocks) (hg : σₛ'.globals = σₛ.globals)
    (ht : ∀ e, Tₛ.set π e = Tₛ'.set π e) (_hls : ls' ⊆ ls) :
    NaAltExec Pₛ σₛ Tₛ lₛ π ns ls := by
  obtain ⟨e, σ, K, hs, hr, ha, hw, hb, h⟩ := he
  exact ⟨e, σ, K, by rw [ht]; exact hs, hr, hh σ hw hb ha, hw, fun b hm => hu b (hb b hm), h.trans hg⟩

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_load_stuck]
theorem naAltExec_load_stuck (o : Order) (P : SimpLang.Prog) (σ : State)
    (T : List Expr) (π π' : ThreadId) (K : Ectx) (e : Expr) (l : Loc) (ls : GSet Loc)
    (ha : NaAltExec P σ T l π' .naExcl ls) (ht : T[π]? = some (fill K e))
    (hlt : π' < T.length) (ho : o ≠ .na2) (hne : π ≠ π')
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => e' = Expr.load o sl(#l)))) : False := by
  obtain ⟨e', σ', K', hs, hr, _⟩ := ha
  refine pool_reach_stuck_not_safe (Λ := simpLang) P _ _ ?_ hs
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π' P _ _ _ _ hs (List.getElem?_set_self hlt)
    (fill_safe_reach (Λ := simpLang) P _ _ _ K' (hr σ')) ?_
  rintro _ σ₁ ⟨K₁, _, rfl, v, rfl⟩
  rw [List.set_set]
  intro hs₁
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π P _ _ _ _ hs₁ ?_
    (fill_safe_reach (Λ := simpLang) P _ _ _ K (hsteps P σ₁)) ?_
  · rw [List.getElem?_set_ne hne.symm]
    exact ht
  rintro _ σ₂ ⟨K₂, _, rfl, rfl⟩ hs₂
  have hπ := (List.getElem?_eq_some_iff.mp ht).choose
  refine pool_safe_implies_app (Λ := simpLang) _ _ π' K₁ σ₂ P _ _
    (hi := safe_implies_storeNa1 σ₂ sv(#l) P v) ?_ hs₂ ?_
  · rw [List.getElem?_set_ne hne]
    exact List.getElem?_set_self hlt
  rintro ⟨l', u, he, hl⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l'
  refine pool_reach_stuck_no_forks (Λ := simpLang) π' P _ _ _ _ _ ?_
    (fill_no_forks (Λ := simpLang) P _ _ _ _ K₁
      (.step _ _ _ _ _ _ (base_prim_step (Λ := simpLang) P _ _ _ _ _ (BaseStep.storeNa1 l u v σ₂ hl)) (.refl _ _))) ?_
  · rw [List.getElem?_set_ne hne]
    exact List.getElem?_set_self hlt
  refine pool_reach_stuck_reach_stuck (Λ := simpLang) P (fill K₂ (.load o sl(#l))) _ π _ ?_ ?_
  · apply stuck_reach_stuck
    apply fill_stuck (Λ := simpLang) (K := K₂)
    refine base_stuck_stuck (Λ := simpLang) _ _ _ ?_ (by solve_sub_redexes_are_values)
    refine ⟨rfl, ?_⟩
    intro t τ efs hstep
    cases hstep <;> simp [stateUpdHeap] at *
  · rw [List.getElem?_set_ne hne.symm]
    exact List.getElem?_set_self (by simpa only [List.length_set] using hπ)

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_store_stuck]
theorem naAltExec_store_stuck (o : Order) (P : SimpLang.Prog) (σ : State)
    (T : List Expr) (π π' : ThreadId) (K : Ectx) (e : Expr) (l : Loc) (ls : GSet Loc) (ns : NaLocsState)
    (ha : NaAltExec P σ T l π' ns ls) (ht : T[π]? = some (fill K e))
    (hlt : π' < T.length) (ho : o ≠ .na2) (hne : π ≠ π')
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => ∃ w : Val, e' = Expr.store o sl(#l) (.val w)))) : False := by
  obtain ⟨e', σ', K', hs, hr, _⟩ := ha
  refine pool_reach_stuck_not_safe (Λ := simpLang) P _ _ ?_ hs
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π' P _ _ _ _ hs (List.getElem?_set_self hlt)
    (fill_safe_reach (Λ := simpLang) P _ _ _ K' (hr σ')) ?_
  rintro _ σ₁ ⟨K₁, _, rfl, v, rfl⟩
  rw [List.set_set]
  intro hs₁
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π P _ _ _ _ hs₁ ?_
    (fill_safe_reach (Λ := simpLang) P _ _ _ K (hsteps P σ₁)) ?_
  · rw [List.getElem?_set_ne hne.symm]
    exact ht
  rintro _ σ₂ ⟨K₂, _, rfl, w, rfl⟩ hs₂
  have hπ := (List.getElem?_eq_some_iff.mp ht).choose
  cases ns with
  | naExcl =>
    refine pool_safe_implies_app (Λ := simpLang) _ _ π' K₁ σ₂ P _ _
      (hi := safe_implies_storeNa1 σ₂ sv(#l) P v) ?_ hs₂ ?_
    · rw [List.getElem?_set_ne hne]
      exact List.getElem?_set_self hlt
    rintro ⟨l', u, he, hl⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l'
    refine pool_reach_stuck_no_forks (Λ := simpLang) π' P _ _ _ _ _ ?_
      (fill_no_forks (Λ := simpLang) P _ _ _ _ K₁
        (.step _ _ _ _ _ _ (base_prim_step (Λ := simpLang) P _ _ _ _ _ (BaseStep.storeNa1 l u v σ₂ hl)) (.refl _ _))) ?_
    · rw [List.getElem?_set_ne hne]
      exact List.getElem?_set_self hlt
    refine pool_reach_stuck_reach_stuck (Λ := simpLang) P (fill K₂ (.store o sl(#l) (.val w))) _ π _ ?_ ?_
    · apply stuck_reach_stuck
      apply fill_stuck (Λ := simpLang) (K := K₂)
      refine base_stuck_stuck (Λ := simpLang) _ _ _ ?_ (by solve_sub_redexes_are_values)
      refine ⟨rfl, ?_⟩
      intro t τ efs hstep
      cases hstep <;> simp [stateUpdHeap] at *
    · rw [List.getElem?_set_ne hne.symm]
      exact List.getElem?_set_self (by simpa only [List.length_set] using hπ)
  | naRead q =>
    refine pool_safe_implies_app (Λ := simpLang) _ _ π' K₁ σ₂ P _ _
      (hi := safe_implies_loadNa1 σ₂ sv(#l) P) ?_ hs₂ ?_
    · rw [List.getElem?_set_ne hne]
      exact List.getElem?_set_self hlt
    rintro ⟨l', u, m, he, hl⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst l'
    refine pool_reach_stuck_no_forks (Λ := simpLang) π' P _ _ _ _ _ ?_
      (fill_no_forks (Λ := simpLang) P _ _ _ _ K₁
        (.step _ _ _ _ _ _ (base_prim_step (Λ := simpLang) P _ _ _ _ _ (BaseStep.loadNa1 l u σ₂ m hl)) (.refl _ _))) ?_
    · rw [List.getElem?_set_ne hne]
      exact List.getElem?_set_self hlt
    refine pool_reach_stuck_reach_stuck (Λ := simpLang) P (fill K₂ (.store o sl(#l) (.val w))) _ π _ ?_ ?_
    · apply stuck_reach_stuck
      apply fill_stuck (Λ := simpLang) (K := K₂)
      refine base_stuck_stuck (Λ := simpLang) _ _ _ ?_ (by solve_sub_redexes_are_values)
      refine ⟨rfl, ?_⟩
      intro t τ efs hstep
      cases hstep <;> simp [stateUpdHeap] at *
    · rw [List.getElem?_set_ne hne.symm]
      exact List.getElem?_set_self (by simpa only [List.length_set] using hπ)

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_free_stuck]
theorem naAltExec_free_stuck (P : SimpLang.Prog) (σ : State)
    (T : List Expr) (π π' : ThreadId) (K : Ectx) (e : Expr) (n : Int) (l : Loc) (ls : GSet Loc) (ns : NaLocsState) (i : Int)
    (ha : NaAltExec P σ T (l +ₗ i) π' ns ls) (ht : T[π]? = some (fill K e))
    (hlt : π' < T.length) (hne : π ≠ π')
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => e' = Expr.freeN sl(#n) sl(#l)))) : False := by
  obtain ⟨e', σ', K', hs, hr, _⟩ := ha
  refine pool_reach_stuck_not_safe (Λ := simpLang) P _ _ ?_ hs
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π' P _ _ _ _ hs (List.getElem?_set_self hlt)
    (fill_safe_reach (Λ := simpLang) P _ _ _ K' (hr σ')) ?_
  rintro _ σ₁ ⟨K₁, _, rfl, v, rfl⟩
  rw [List.set_set]
  intro hs₁
  refine pool_safe_safe_reach_stuck (Λ := simpLang) π P _ _ _ _ hs₁ ?_
    (fill_safe_reach (Λ := simpLang) P _ _ _ K (hsteps P σ₁)) ?_
  · rw [List.getElem?_set_ne hne.symm]
    exact ht
  rintro _ σ₂ ⟨K₂, _, rfl, rfl⟩ hs₂
  have hπ := (List.getElem?_eq_some_iff.mp ht).choose
  refine pool_safe_implies_app (Λ := simpLang) _ _ π K₂ σ₂ P _ _
    (hi := safe_implies_freeN σ₂ sv(#l) sv(#n) P) ?_ hs₂ ?_
  · exact List.getElem?_set_self (by simpa only [List.length_set] using hπ)
  rintro ⟨l', n', he, he', hn, hd, hrange⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at he he'
  subst l' n'
  have hstep := fill_no_fork (Λ := simpLang) P _ _ _ _ K₂
    (base_prim_step (Λ := simpLang) P _ _ _ _ _ (BaseStep.freeN l σ₂ n hn hd hrange))
  have hsteps' := StepsNoFork.step _ _ _ _ _ _ hstep (.refl _ _)
  refine pool_reach_stuck_no_forks (Λ := simpLang) π P _ _ _ _ _ ?_ hsteps' ?_
  · exact List.getElem?_set_self (by simpa only [List.length_set] using hπ)
  rw [List.set_set, List.set_comm _ _ hne.symm]
  refine pool_reach_stuck_reach_stuck (Λ := simpLang) P _ _ π' _ ?_
    (List.getElem?_set_self (by simpa only [List.length_set] using hlt))
  apply fill_reach_stuck
  have hs₃ := pool_safe_no_forks (Λ := simpLang) P _ _ _ π _ _ hs₂
    (List.getElem?_set_self (by simpa only [List.length_set] using hπ)) hsteps'
  rw [List.set_set, List.set_comm _ _ hne.symm] at hs₃
  cases ns with
  | naExcl =>
    refine pool_safe_implies_app (Λ := simpLang) _ _ π' K₁ _ P _ _
      (hi := safe_implies_storeNa1 _ sv(#(l +ₗ i)) P v) ?_ hs₃ ?_
    · exact List.getElem?_set_self (by simpa only [List.length_set] using hlt)
    rintro ⟨p, u, he, hl⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst p
    obtain ⟨hh, hnot⟩ := (lookup_freeMem_some l (l +ₗ i) n.toNat σ₂.heap _).mp hl
    have hi := (hrange i).mp (by rw [hh]; rfl)
    simp only [locAdd, ne_eq, not_true_eq_false, false_or] at hnot
    omega
  | naRead q =>
    refine pool_safe_implies_app (Λ := simpLang) _ _ π' K₁ _ P _ _
      (hi := safe_implies_loadNa1 _ sv(#(l +ₗ i)) P) ?_ hs₃ ?_
    · exact List.getElem?_set_self (by simpa only [List.length_set] using hlt)
    rintro ⟨p, u, m, he, hl⟩
    simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
    subst p
    obtain ⟨hh, hnot⟩ := (lookup_freeMem_some l (l +ₗ i) n.toNat σ₂.heap _).mp hl
    have hi := (hrange i).mp (by rw [hh]; rfl)
    simp only [locAdd, ne_eq, not_true_eq_false, false_or] at hnot
    omega

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_step]
theorem naAltExec_step (P : SimpLang.Prog) (σ σ' : State) (T : List Expr)
    (π π' : ThreadId) (ns : NaLocsState) (ls : GSet Loc) (e e' : Expr) (l : Loc) (K : Ectx)
    (ha : NaAltExec P σ T l π' ns ls) (ht : T[π]? = some (fill K e)) (hne : π ≠ π')
    (hsteps : ∀ τ : State, HeapWf τ → τ.usedDynBlocks ⊆ σ.usedDynBlocks →
      τ.globals = σ.globals →
      (∀ l v₁ v₂, l ∉ ls → σ.heap[l]? = some v₁ → τ.heap[l]? = some v₂ → v₁ = v₂) →
      SafeReach (Λ := simpLang) P e τ (fun u τ' =>
        u = e' ∧
        (∀ l v₁ v₂, l ∉ ls → σ'.heap[l]? = some v₁ → τ'.heap[l]? = some v₂ → v₁ = v₂) ∧
        HeapWf τ' ∧ τ'.usedDynBlocks ⊆ σ'.usedDynBlocks ∧ τ'.globals = σ'.globals)) :
    NaAltExec P σ' (T.set π (fill K e')) l π' ns ls := by
  obtain ⟨e'', τ, K', hs, hr, hh, hw, hu, hg⟩ := ha
  have ht' : (T.set π' (fill K' e''))[π]? = some (fill K e) := by
    rw [List.getElem?_set_ne hne.symm]
    exact ht
  obtain ⟨_, τ', ⟨rfl, hh', hw', hu', hg'⟩, hs'⟩ :=
    pool_safe_safe_reach (Λ := simpLang) π P _ e τ _ K hs ht' (hsteps τ hw hu hg hh)
  refine ⟨e'', τ', K', ?_, hr, hh', hw', hu', hg'⟩
  rw [List.set_comm _ _ hne]
  exact hs'

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_fork]
theorem naAltExec_fork (P : SimpLang.Prog) (σ : State) (π π' : ThreadId) (T : List Expr)
    (e e' : Expr) (p : Loc) (ns : NaLocsState) (ls : GSet Loc) (efs : List Expr)
    (ha : NaAltExec P σ T p π' ns ls) (ht : T[π]? = some e)
    (hne : π ≠ π') (hlt : π' < T.length)
    (hstep : ∀ τ, PrimStep (Λ := simpLang) P e τ e' τ efs) :
    NaAltExec P σ (T.set π e' ++ efs) p π' ns ls := by
  obtain ⟨e'', τ, K, hs, h⟩ := ha
  have hπ := (List.getElem?_eq_some_iff.mp ht).choose
  rw [← List.set_append_left _ _ hπ]
  refine ⟨e'', τ, K, ?_, h⟩
  rw [List.set_comm _ _ hne, List.set_append_left _ _ hlt,
    List.set_append_left _ _ (by simpa only [List.length_set] using hπ)]
  refine pool_steps_safe (Λ := simpLang) P _ [π] _ _ _ ?_ hs
  apply (pool_steps_single ..).mp
  refine prim_step_pool_step _ _ _ _ _ _ _ _ (hstep τ) ?_
  rw [List.getElem?_set_ne hne.symm]
  exact ht

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_alt_exec_pure]
theorem naAltExec_pure (P : SimpLang.Prog) (σ : State) (π : Nat) (π' : ThreadId) (T : List Expr)
    (e e' : Expr) (p : Loc) (ns : NaLocsState) (ls : GSet Loc)
    (ha : NaAltExec P σ T p π' ns ls) (ht : T[π]? = some e)
    (hstep : ∀ τ : State, τ.globals = σ.globals → PrimStep (Λ := simpLang) P e τ e' τ []) :
    NaAltExec P σ (T.set π e') p π' ns ls := by
  obtain ⟨e'', τ, K, hs, hr, hh, hw, hu, hg⟩ := ha
  refine ⟨e'', τ, K, ?_, hr, hh, hw, hu, hg⟩
  by_cases he : π' = π
  · subst π'
    rw [List.set_set]
    exact hs
  rw [List.set_comm _ _ (Ne.symm he)]
  refine pool_steps_safe (Λ := simpLang) P _ [π] _ _ _ ?_ hs
  apply (pool_steps_single ..).mp
  refine no_fork_pool_step _ _ _ _ _ _ _ (hstep τ hg) ?_
  rw [List.getElem?_set_ne he]
  exact ht

end NaAltExec

section NaLocsWf

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_init]
theorem naLocsWf_init (P : SimpLang.Prog) (σ : State) (e : Expr) : NaLocsWf [∅] P σ [e] := by
  intro π col hc
  cases π with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst col
    exact ⟨[], by simp⟩
  | succ π => simp at hc

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_combined_state_load]
theorem naLocsWf_combined_state_load (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (K : Ectx) (e : Expr) (o : Order) (l : Loc) (col : Col)
    (hw : NaLocsWf cols P σ T) (ht : T[π]? = some (fill K e)) (ho : o ≠ .na2)
    (hlen : cols.length = T.length) (hc : cols[π]? = some col)
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => e' = Expr.load o sl(#l)))) :
    ∃ q, combineNaLocsList cols l = combineNaLocs (some (Prod.snd <$> col[l]?)) (some (naRead <$> q)) := by
  refine combineNaLocsList_single_not_excl cols col _ π hc ?_
  intro π' c hne hc'
  have hlt := (List.getElem?_eq_some_iff.mp hc').choose
  rw [hlen] at hlt
  match hl : c[l]? with
  | none => trivial
  | some (_, .naRead _) => trivial
  | some (p, .naExcl) =>
    obtain ⟨ls, hin, ha⟩ := hw π' c hc'
    have hmem := hin _ _ _ hl
    exact (naAltExec_load_stuck o P σ T π π' K e l _ (ha _ _ hmem)
      ht hlt ho hne.symm hsteps).elim

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_combined_state_store]
theorem naLocsWf_combined_state_store (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (K : Ectx) (e : Expr) (o : Order) (l : Loc) (col : Col)
    (hw : NaLocsWf cols P σ T) (ht : T[π]? = some (fill K e)) (ho : o ≠ .na2)
    (hlen : cols.length = T.length) (hc : cols[π]? = some col)
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => ∃ w : Val, e' = Expr.store o sl(#l) (.val w)))) :
    combineNaLocsList cols l = some (Prod.snd <$> col[l]?) := by
  refine combineNaLocsList_single cols col _ π hc ?_
  intro π' c hne hc'
  have hlt := (List.getElem?_eq_some_iff.mp hc').choose
  rw [hlen] at hlt
  match hl : c[l]? with
  | none => rfl
  | some (p, ns) =>
    obtain ⟨ls, hin, ha⟩ := hw π' c hc'
    have hmem := hin _ _ _ hl
    exact (naAltExec_store_stuck o P σ T π π' K e l _ ns (ha _ _ hmem)
      ht hlt ho hne.symm hsteps).elim

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_combined_state_Free]
theorem naLocsWf_combined_state_free (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (K : Ectx) (e : Expr) (n : Int) (l : Loc) (col : Col)
    (hw : NaLocsWf cols P σ T) (ht : T[π]? = some (fill K e))
    (hlen : cols.length = T.length) (hc : cols[π]? = some col)
    (hsteps : ∀ P' σ', SafeReach (Λ := simpLang) P' e σ'
      (PostInEctx (Λ := simpLang) (fun e' _ => e' = Expr.freeN sl(#n) sl(#l)))) :
    ∀ i, combineNaLocsList cols (l +ₗ i) = some (Prod.snd <$> col[(l +ₗ i)]?) := by
  intro i
  refine combineNaLocsList_single cols col _ π hc ?_
  intro π' c hne hc'
  have hlt := (List.getElem?_eq_some_iff.mp hc').choose
  rw [hlen] at hlt
  match hl : c[(l +ₗ i)]? with
  | none => rfl
  | some (p, ns) =>
    obtain ⟨ls, hin, ha⟩ := hw π' c hc'
    have hmem := hin _ _ _ hl
    exact (naAltExec_free_stuck P σ T π π' K e n l _ ns i (ha _ _ hmem)
      ht hlt hne.symm hsteps).elim

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_insert_store]
theorem naLocsWf_insert_store (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (K : Ectx) (lₛ lₜ : Loc) (col : Col) (e : Expr)
    (hw : NaLocsWf cols P σ T) (hwf : HeapWf σ) (hc : cols[π]? = some col)
    (hs : PoolSafe (Λ := simpLang) P (T.set π (fill K e)) σ)
    (hr : ∀ τ, SafeReach (Λ := simpLang) P e τ
      (PostInEctx (Λ := simpLang) (fun e' _ => ∃ v' : Val, e' = Expr.store .na1 sl(#lₛ) (.val v')))) :
    NaLocsWf (cols.set π (col.insert lₛ (lₜ, naExcl))) P σ T := by
  intro π' c hc'
  by_cases he : π' = π
  · subst π'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).choose] at hc'
    cases hc'
    obtain ⟨ls, hin, ha⟩ := hw π col hc
    refine ⟨(lₛ, naExcl) :: ls, ?_, ?_⟩
    · intro p t ns hp
      rcases lookup_insert_some.mp hp with ⟨rfl, he⟩ | ⟨_, hl⟩
      · cases he
        exact .head _
      · exact .tail _ (hin p t ns hl)
    intro p ns hp
    simp only [List.filter_cons, beq_self_eq_true, ite_true, List.map_cons, Iris.Std.LawfulSet.ofList_cons]
    rcases List.mem_cons.mp hp with he | hm
    · cases he
      refine naAltExec_intro _ σ P σ T π K _ _ e hwf (fun _ h => h) rfl (fun _ _ => rfl) hs hr
    · refine naAltExec_mono P σ σ T T π p ns _ _ (ha p ns hm) ?_
        (fun _ h => h) rfl (fun _ => rfl) ?_
      · intro τ _ _ hh l v w hnot
        exact hh l v w (fun h => hnot (Iris.Std.LawfulSet.mem_insert.mpr (.inr h)))
      · exact fun _ h => Iris.Std.LawfulSet.mem_insert.mpr (.inr h)
  rw [List.getElem?_set_ne (Ne.symm he)] at hc'
  exact hw π' c hc'

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_insert_load]
theorem naLocsWf_insert_load (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (K : Ectx) (lₛ lₜ : Loc) (col : Col) (q : Qp) (e : Expr)
    (hw : NaLocsWf cols P σ T) (hwf : HeapWf σ) (hc : cols[π]? = some col)
    (hs : PoolSafe (Λ := simpLang) P (T.set π (fill K e)) σ)
    (hr : ∀ τ, SafeReach (Λ := simpLang) P e τ
      (PostInEctx (Λ := simpLang) (fun e' _ => e' = Expr.load .na1 sl(#lₛ)))) :
    NaLocsWf (cols.set π (col.insert lₛ (lₜ, naRead q))) P σ T := by
  intro π' c hc'
  by_cases he : π' = π
  · subst π'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).choose] at hc'
    cases hc'
    obtain ⟨ls, hin, ha⟩ := hw π col hc
    refine ⟨(lₛ, naRead q) :: ls, ?_, ?_⟩
    · intro p t ns hp
      rcases lookup_insert_some.mp hp with ⟨rfl, he⟩ | ⟨_, hl⟩
      · cases he
        exact .head _
      · exact .tail _ (hin p t ns hl)
    intro p ns hp
    simp only [List.filter_cons, beq_iff_eq, reduceCtorEq, ite_false]
    rcases List.mem_cons.mp hp with he | hm
    · cases he
      refine naAltExec_intro _ σ P σ T π K _ _ e hwf (fun _ h => h) rfl (fun _ _ => rfl) hs ?_
      intro τ
      refine safe_reach_mono (Λ := simpLang) P e τ _ _ (hr τ) ?_
      intro u τ' h
      refine post_in_ectx_mono _ _ _ _ h ?_
      exact fun _ _ h => ⟨sv(#()), h⟩
    · exact ha p ns hm
  rw [List.getElem?_set_ne (Ne.symm he)] at hc'
  exact hw π' c hc'

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_delete]
theorem naLocsWf_delete (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (l : Loc) (col : Col) (hw : NaLocsWf cols P σ T) (hc : cols[π]? = some col) :
    NaLocsWf (cols.set π (col.erase l)) P σ T := by
  intro π' c hc'
  by_cases he : π = π'
  · subst π'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).choose] at hc'
    cases hc'
    obtain ⟨ls, hin, ha⟩ := hw π col hc
    refine ⟨ls, ?_, ha⟩
    intro p t ns hp
    by_cases h : p = l
    · subst p
      simp at hp
    rw [lookup_erase_ne h] at hp
    exact hin p t ns hp
  rw [List.getElem?_set_ne he] at hc'
  exact hw π' c hc'

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_pure]
theorem naLocsWf_pure (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (e e' : Expr) (hw : NaLocsWf cols P σ T) (ht : T[π]? = some e)
    (hstep : ∀ τ : State, τ.globals = σ.globals → PrimStep (Λ := simpLang) P e τ e' τ []) :
    NaLocsWf cols P σ (T.set π e') := by
  intro π' c hc
  obtain ⟨ls, hin, ha⟩ := hw π' c hc
  exact ⟨ls, hin, fun p ns h => naAltExec_pure P σ π π' T e e' p ns _ (ha p ns h) ht hstep⟩

open Iris.Std.LawfulSet Stdpp

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_store]
theorem naLocsWf_store (σ : State) (l : Loc) (v v' : Val)
    (T : List Expr) (π : Nat) (K : Ectx) (P : SimpLang.Prog) (cols : Cols) (col : Col) (o : Order)
    (hw : NaLocsWf cols P σ T) (hc : cols[π]? = some col)
    (hex : o = .na1 ∨ (o = .sc ∧
      ∀ (l' t : Loc) ns τ, col[l']? = some (t, ns) →
        SafeReach (Λ := simpLang) P (fill K sl(#())) τ (PostInEctx (Λ := simpLang) (fun e' _ =>
          ∃ u : Val, e' = match ns with
            | .naExcl => Expr.store .na1 sl(#l') (.val u)
            | .naRead _ => Expr.load .na1 sl(#l')))))
    (hl : σ.heap[l]? = some (.read 0, v))
    (ht : T[π]? = some (fill K (.store o sl(#l) (.val v'))))
    (hs : PoolSafe (Λ := simpLang) P T σ) (hwf : HeapWf σ) (hlen : cols.length = T.length) :
    NaLocsWf cols P (stateUpdHeap (·.insert l (.read 0, v')) σ) (T.set π (fill K sl(#()))) := by
  intro π' c hc'
  have ho : o ≠ .na2 := by rcases hex with rfl | ⟨rfl, _⟩ <;> decide
  have hlt := (List.getElem?_eq_some_iff.mp hc').choose
  rw [hlen] at hlt
  by_cases hπ : π = π'
  · subst π'
    rw [hc] at hc'
    cases hc'
    obtain ⟨ls, hin, ha⟩ := hw π col hc
    rcases hex with rfl | ⟨rfl, hcol⟩
    · refine ⟨(l, naExcl) :: ls, fun p t ns hp => .tail _ (hin p t ns hp), ?_⟩
      intro p ns hp
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.map_cons, ofList_cons]
      rcases List.mem_cons.mp hp with he | hm
      · cases he
        refine naAltExec_intro .naExcl σ P _ _ π K _ _ (.store .na1 sl(#l) (.val v'))
          hwf (fun _ h => h) rfl ?_ ?_ ?_
        · intro k hk
          exact lookup_insert_ne (fun he => hk (mem_insert.mpr (.inl he)))
        · rw [List.set_set, list_insert_id ht]
          exact hs
        · exact fun τ => safe_reach_refl (Λ := simpLang) _ _ _ _
            (post_in_ectx_intro (Λ := simpLang) _ _ _ ⟨v', rfl⟩)
      · refine naAltExec_mono P _ σ _ T π p ns _ _ (ha p ns hm) ?_
          (fun _ h => h) rfl (fun e => List.set_set _) ?_
        · intro τ _ _ hh k v₁ v₂ hk
          have hne : k ≠ l := fun he => hk (mem_insert.mpr (.inl he))
          dsimp only [stateUpdHeap]
          rw [lookup_insert_ne hne]
          exact hh k v₁ v₂ (fun h => hk (mem_insert.mpr (.inr h)))
        · exact fun _ h => mem_insert.mpr (.inr h)
    · refine ⟨(fmap Prod.snd col).toList, ?_, ?_⟩
      · intro p t ns hp
        exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (by rw [lookup_fmap, hp]; rfl)
      intro p ns hp
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, lookup_fmap] at hp
      obtain ⟨⟨t, _⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hp
      refine naAltExec_intro _ _ P _ _ π [] _ _ (fill K sl(#()))
        (heapWf_insert σ l _ hwf (by rw [hl]; rfl)) (fun _ h => h) rfl
        (fun _ _ => rfl) ?_ (hcol p t _ · he)
      have hempty (e : Expr) : fill [] e = e := fill_empty (Λ := simpLang) e
      rw [hempty, List.set_set]
      refine pool_safe_no_forks (Λ := simpLang) P T _ _ π _ _ hs ht
        (fill_no_forks (Λ := simpLang) P _ _ _ _ K ?_)
      exact .step _ _ _ _ _ _ (base_prim_step (Λ := simpLang) P _ _ _ _ _
        (BaseStep.storeSc l v v' σ hl)) (.refl _ _)
  obtain ⟨ls, hin, ha⟩ := hw π' c hc'
  refine ⟨ls, hin, ?_⟩
  intro p ns hp
  by_cases he : l = p
  · subst p
    refine (naAltExec_store_stuck o P σ T π π' K _ l _ ns (ha l ns hp)
      ht hlt ho hπ ?_).elim
    exact fun _ _ => safe_reach_refl (Λ := simpLang) _ _ _ _
      (post_in_ectx_intro (Λ := simpLang) _ _ _ ⟨v', rfl⟩)
  refine naAltExec_step P _ _ T π π' ns _ _ sl(#()) _ K (ha p ns hp) ht hπ ?_
  intro τ hwτ hu hg hh
  refine safe_reach_safe_implies (Λ := simpLang) _ _ _ P _
    (hi := @safe_implies_storeScNa1 o τ _ P v' ⟨ho⟩) ?_
  rintro ⟨l', w, he', hl'⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he'
  subst l'
  refine safe_reach_store P l v' τ o _ ho (safe_reach_refl (Λ := simpLang) _ _ _ _
    ⟨rfl, ?_, heapWf_insert τ l _ hwτ (by rw [hl']; rfl), hu, hg⟩)
  intro k a b hk ha hb
  dsimp only [stateUpdHeap] at ha hb
  by_cases h : k = l
  · subst k
    simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at ha hb
    exact ha.symm.trans hb
  rw [lookup_insert_ne h] at ha hb
  exact hh k a b hk ha hb

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_load]
theorem naLocsWf_load (σ : State) (l : Loc) (n : Nat) (v : Val) (T : List Expr)
    (π : Nat) (K : Ectx) (P : SimpLang.Prog) (cols : Cols) (o : Order)
    (hw : NaLocsWf cols P σ T) (hl : σ.heap[l]? = some (.read n, v))
    (ht : T[π]? = some (fill K (.load o sl(#l)))) (ho : o ≠ .na2)
    (_hs : PoolSafe (Λ := simpLang) P T σ) (hlen : cols.length = T.length) :
    NaLocsWf cols P σ (T.set π (fill K (.val v))) := by
  intro π' c hc
  have hlt := (List.getElem?_eq_some_iff.mp hc).choose
  rw [hlen] at hlt
  by_cases hπ : π = π'
  · subst π'
    unfold NaAltExec
    simp only [List.set_set]
    exact hw π c hc
  obtain ⟨ls, hin, ha⟩ := hw π' c hc
  refine ⟨ls, hin, ?_⟩
  intro p ns hp
  by_cases hmem : (l, naExcl) ∈ ls
  · refine (naAltExec_load_stuck o P σ T π π' K _ l _ (ha l .naExcl hmem)
      ht hlt ho hπ ?_).elim
    exact fun _ _ => safe_reach_refl (Λ := simpLang) _ _ _ _
      (post_in_ectx_intro (Λ := simpLang) _ _ _ rfl)
  refine naAltExec_step P _ _ T π π' ns _ _ (.val v) _ K (ha p ns hp) ht hπ ?_
  intro τ hwτ hu hg hh
  refine safe_reach_safe_implies (Λ := simpLang) _ _ _ P _
    (hi := @safe_implies_loadScNa1 o τ _ P ⟨ho⟩) ?_
  rintro ⟨l', w, m, he, hl'⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq] at he
  subst l'
  refine safe_reach_load P l w τ o _ m ho hl'
    (safe_reach_refl (Λ := simpLang) _ _ _ _ ⟨?_, hh, hwτ, hu, hg⟩)
  have hagree := hh l _ _ ?_ hl hl'
  · exact congrArg Expr.val (Prod.mk.inj hagree).2.symm
  intro hm
  obtain ⟨⟨p, s⟩, h, he⟩ := List.mem_map.mp (mem_ofList.mpr hm)
  simp only [List.mem_filter, beq_iff_eq] at h
  exact hmem (by simpa only [show p = l from he, h.2] using h.1)

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_alloc]
theorem naLocsWf_alloc (cols : Cols) (P : SimpLang.Prog) (σ : State) (n : Int)
    (T : List Expr) (π : Nat) (v : Val) (K : Ectx) (hw : NaLocsWf cols P σ T)
    (hn : 0 < n) (ht : T[π]? = some (fill K (.allocN sl(#n) (.val v)))) (hwf : HeapWf σ) :
    NaLocsWf cols P
      ⟨heapArray (dynLoc (fresh σ.usedDynBlocks)) (List.replicate n.toNat v) ∪ₘ σ.heap,
        {fresh σ.usedDynBlocks} ∪ σ.usedDynBlocks, σ.globals⟩
      (T.set π (fill K sl(#(dynLoc (fresh σ.usedDynBlocks))))) := by
  intro π' c hc
  obtain ⟨ls, hin, ha⟩ := hw π' c hc
  refine ⟨ls, hin, ?_⟩
  intro p ns hp
  let b := fresh σ.usedDynBlocks
  have hf : b ∉ σ.usedDynBlocks := is_fresh _
  by_cases he : π = π'
  · subst π'
    refine naAltExec_mono P _ σ _ T π p ns _ _ (ha p ns hp) ?_
      (fun _ h => mem_union.mpr (.inr h)) rfl (fun _ => List.set_set _) (fun _ h => h)
    intro τ hwτ hu hh l x y hl hx hy
    have hd := heapArray_map_disjoint σ.heap (dynLoc b) (List.replicate n.toNat v) (by
      intro i _ _
      apply Option.not_isSome_iff_eq_none.mp
      intro h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      exact hf (hwf b (0 + i) w hw))
    rcases (lookup_union_some hd).mp hx with h | h
    · obtain ⟨i, _, _, rfl, _, _⟩ := (heapArray_lookup ..).mp h
      exact (hf (hu b (hwτ b (0 + i) y hy))).elim
    · exact hh l x y hl h hy
  refine naAltExec_step P _ _ T π π' ns _ _ sl(#(dynLoc b)) _ K (ha p ns hp) ht he ?_
  intro τ hwτ hu hg hh
  refine safe_reach_base_step (Λ := simpLang) P _ _ _ _ _
    (BaseStep.allocN n v τ b hn (fun h => hf (hu b h)) ?_) ?_
  · intro i
    apply Option.not_isSome_iff_eq_none.mp
    intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact hf (hu b (hwτ b (0 + i) w hw))
  refine safe_reach_refl (Λ := simpLang) _ _ _ _
    ⟨rfl, ?_, heapWf_initMem b n.toNat τ v hwτ, ?_, hg⟩
  · intro l x y hl hx hy
    dsimp only [stateUpdUsedDynBlocks, stateInitHeap, stateUpdHeap] at hy
    rcases lookup_union_some_raw.mp hx with hx | ⟨hnx, hx⟩ <;>
      rcases lookup_union_some_raw.mp hy with hy | ⟨hny, hy⟩
    · obtain ⟨i, w, _, rfl, rfl, hw⟩ := (heapArray_lookup ..).mp hx
      obtain ⟨j, z, _, hij, rfl, hz⟩ := (heapArray_lookup ..).mp hy
      obtain rfl := locAdd_inj _ hij
      rw [Option.some.inj (hw.symm.trans hz)]
    · exact (Option.not_mem_none x (hny ▸ hx)).elim
    · exact (Option.not_mem_none y (hnx ▸ hy)).elim
    · exact hh l x y hl hx hy
  · intro b' hb
    exact mem_union.mpr ((mem_union.mp hb).imp_right (hu b'))

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_free]
theorem naLocsWf_free (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (π : Nat) (n : Int) (l : Loc) (K : Ectx)
    (hw : NaLocsWf cols P σ T) (ht : T[π]? = some (fill K (.freeN sl(#n) sl(#l)))) :
    NaLocsWf cols P (stateUpdHeap (freeMem l n.toNat) σ) (T.set π (fill K sl(#()))) := by
  intro π' c hc
  obtain ⟨ls, hin, ha⟩ := hw π' c hc
  refine ⟨ls, hin, ?_⟩
  intro p ns hp
  by_cases he : π = π'
  · subst π'
    refine naAltExec_mono P _ σ _ T π p ns _ _ (ha p ns hp) ?_
      (fun _ h => h) rfl (fun _ => List.set_set _) (fun _ h => h)
    intro τ _ _ hh k x y hk hx
    exact hh k x y hk ((lookup_freeMem_some ..).mp hx).1
  refine naAltExec_step P _ _ T π π' ns _ _ sl(#()) _ K (ha p ns hp) ht he ?_
  intro τ hwτ hu hg hh
  refine safe_reach_safe_implies (Λ := simpLang) _ _ _ P _
    (hi := safe_implies_freeN τ sv(#l) sv(#n) P) ?_
  rintro ⟨l', m, hl, hm, hn, hd, hrange⟩
  simp only [Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at hl hm
  subst l' m
  refine safe_reach_base_step (Λ := simpLang) P _ _ _ _ _ (BaseStep.freeN l τ n hn hd hrange)
    (safe_reach_refl (Λ := simpLang) _ _ _ _ ⟨rfl, ?_, heapWf_freeMem l n.toNat τ hwτ, hu, hg⟩)
  intro k x y hk hx hy
  exact hh k x y hk ((lookup_freeMem_some ..).mp hx).1 ((lookup_freeMem_some ..).mp hy).1

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_wf_fork]
theorem naLocsWf_fork (cols : Cols) (P : SimpLang.Prog) (σ : State) (T : List Expr)
    (K : Ectx) (e : Expr) (π : Nat) (hw : NaLocsWf cols P σ T)
    (ht : T[π]? = some (fill K (.fork e))) (hc : cols[π]? = some ∅)
    (hlen : T.length = cols.length) :
    NaLocsWf (cols ++ [∅]) P σ (T.set π (fill K sl(#())) ++ [e]) := by
  intro π' c hc'
  by_cases hb : π' < cols.length
  · rw [List.getElem?_append_left hb] at hc'
    obtain ⟨ls, hin, ha⟩ := hw π' c hc'
    by_cases he : π = π'
    · subst π'
      rw [hc] at hc'
      cases hc'
      exact ⟨[], by simp⟩
    refine ⟨ls, hin, ?_⟩
    intro p ns hp
    refine naAltExec_fork P σ π π' T _ _ p ns _ [e] (ha p ns hp) ht he (hlen ▸ hb) ?_
    intro τ
    exact fill_prim_step (Λ := simpLang) P K _ _ _ _ _ (base_prim_step (Λ := simpLang) P
      _ _ _ _ _ (BaseStep.fork e τ))
  rw [List.getElem?_append_right (Nat.le_of_not_lt hb), List.getElem?_singleton] at hc'
  split at hc' <;> cases hc'
  exact ⟨[], by simp⟩

end NaLocsWf

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_in_L]
def NaLocsInL (cols : Cols) (L : GSet (Block × Block)) : Prop :=
  ∀ (π : Nat) (col : Col) l x, cols[π]? = some col → col[l]? = some x →
    ∃ b, (b, Loc.block l) ∈ L

section NaLocsInL

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_in_L_init]
theorem naLocsInL_init (L : GSet (Block × Block)) : NaLocsInL [∅] L := by
  intro π col l x hc hl
  cases π with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst col
    simp at hl
  | succ π => simp at hc

@[rocq_alias simuliris.simulang.na_inv.na_locs.na_locs_in_L_extend]
theorem naLocsInL_extend (cols : Cols) (L : GSet (Block × Block)) (bₜ bₛ : Block)
    (hw : NaLocsInL cols L) : NaLocsInL cols ({(bₜ, bₛ)} ∪ L) := by
  intro π col l x hc hl
  obtain ⟨b, hb⟩ := hw π col l x hc hl
  exact ⟨b, Iris.Std.LawfulSet.mem_union.mpr (.inr hb)⟩

end NaLocsInL
end Simuliris.SimuLang.NaInv
