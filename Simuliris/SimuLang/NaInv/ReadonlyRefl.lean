/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/readonly_refl.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenRefl
public import Simuliris.SimuLang.PureRefl
public import Simuliris.SimuLang.NaInv.Inv

/-! Structural reflexivity for read-only expressions. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv
open SimpLang Iris Iris.BI BigSepL2 BigSepL

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.readonly_wf]
def ReadonlyWf : ExprHead → Prop
  | .val v => ValWf v
  | .load o => o ≠ .na2
  | .freeN | .fork | .call | .store _ => False
  | _ => True

section Refl
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)
local notation "Ms" => List ((((Loc × Loc) × Val) × Val) × Qp)
local notation "Col" => GMap Loc (Loc × NaLocsState)
local notation "simE" => simExpr (Λ := simpLang)

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.pointsto_list]
def pointstoList (ms : Ms) : IProp GF :=
  iprop([∗list] _i ↦ m ∈ ms, let ((((t, s), v), w), q) := m
    iprop(t ↦t{q} v ∗ s ↦s{q} w ∗ val_rel v w ∗ t ↔h s))

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.na_locs_in_pointsto_list]
def NaLocsInPointstoList (ms : Ms) (col : Col) : Prop :=
  ∀ (s t : Loc) ns, col[s]? = some (t, ns) →
    ∃ (i : Nat) (v w : Val), ms[i]? = some ((((t, s), v), w), match ns with
      | .naRead q => q
      | .naExcl => 1)

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.sim_bij_load_pointstolist]
theorem sim_bij_load_pointstolist (ms : Ms) (π : ThreadId) (lₜ lₛ : Loc) (Φ : Expr → Expr → IProp GF)
    (col : Col) (o : Order) (ho : o ≠ .na2) (hin : NaLocsInPointstoList ms col) :
    ⊢ lₜ ↔h lₛ -∗ naLocs π col -∗ pointstoList ms -∗
      (∀ vₜ vₛ, val_rel vₜ vₛ -∗ naLocs π col -∗ pointstoList ms -∗
        simE Φ π (.val vₜ) (.val vₛ)) -∗
      simE Φ π (.load o sl(#lₜ)) (.load o sl(#lₛ)) := by
  iintro Hv Hc Hms HΦ
  cases he : col[lₛ]? with
  | some p =>
    obtain ⟨t, ns⟩ := p
    obtain ⟨i, v, w, hm⟩ := hin lₛ t ns he
    unfold pointstoList
    icases (bigSepL_lookup_acc hm).mp $$ Hms with ⟨⟨Ht, Hs, #Hval, Hl⟩, Hms⟩
    ihave %heq := heapbij_loc_inj $$ Hv Hl
    subst t
    have hord : o = .sc ∨ o = .na1 := by cases o <;> simp_all
    to_source
    iapply sourceRed_load π o lₛ _ w _ hord $$ Hs
    iintro Hs
    to_target
    iapply targetRed_load o lₜ _ v _ hord $$ Ht
    iintro Ht
    to_sim
    iapply HΦ $$ Hval Hc
    ispecialize Hms $$ %((((lₜ, lₛ), v), w), match (generalizing := false) ns with | .naRead q => q | .naExcl => (1 : Qp))
      [Ht Hs Hl]
    · dsimp only
      iframe Ht Hs Hval Hl
    rw [Stdpp.list_insert_id hm]
    iexact Hms
  | none =>
    iapply sim_bij_load π lₜ lₛ Φ col o he ho $$ Hv Hc
    iintro %v %w H Hc
    iapply HΦ $$ H Hc Hms

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.readonly_thread_own]
def readonlyThreadOwn (ms : Ms) (col : Col) (π : ThreadId) : IProp GF :=
  iprop(⌜NaLocsInPointstoList ms col⌝ ∗ naLocs π col ∗ pointstoList ms)

@[rocq_alias simuliris.simulang.na_inv.readonly_refl.readonly_log_rel_structural]
theorem readonly_logRel_structural (ms : Ms) (col : Col) :
    LogRelStructural (GF := GF) locRel (readonlyThreadOwn ms col) ReadonlyWf := by
  intro t s
  dsimp only
  intro hw he
  cases s <;> cases t <;> cases he
  all_goals
    try exact False.elim hw
  all_goals
    try
      exact pure_logRel_structural locRel (readonlyThreadOwn ms col) heapbij_loc_func
        heapbij_loc_inj heapbij_loc_shift sim_bij_contains_globalbij _ _ hw rfl
  all_goals
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
    first | iintro ⟨IH, IH₁⟩ | iintro IH
  · iapply logRel_allocN locRel _ _ _ _ _ ?_ $$ IH IH₁
    intro n v w π Ψ hn
    iintro Ht' Hv Hcont
    target_alloc lₜ as Ht Hat
    · exact hn
    source_alloc lₛ as Hs Has
    · exact hn
    iapply sim_bij_insertN π lₜ lₛ _ _ _ _ n.toNat Ψ (by omega)
      List.length_replicate List.length_replicate $$ Hat Has Ht Hs [Hv]
    · ihave #Hv := Hv
      have h := bigSepL2_replicate_left (Φ := fun _ => genValRel (GF := GF) locRel)
        (l := List.replicate n.toNat w) (x := v)
      rw [List.length_replicate] at h
      iapply h.mpr
      generalize n.toNat = m
      iinduction m with
      | zero =>
        rw [List.replicate_zero]
        iapply bigSepL_nil.mpr
        itrivial
      | succ m ihm =>
        rw [List.replicate_succ]
        iapply bigSepL_cons.mpr
        iframe Hv ihm
    iintro Hrel
    iapply Hcont $$ %lₜ %lₛ Ht' Hrel
  · iapply logRel_load locRel _ _ _ _ ?_ $$ IH
    intro lₜ lₛ π Ψ
    unfold readonlyThreadOwn
    iintro ⟨%hin, Hc, Hms⟩ Hv Hcont
    iapply sim_bij_load_pointstolist ms π lₜ lₛ Ψ col _ hw hin $$ Hv Hc Hms
    iintro %v %w Hv Hc Hms
    iapply Hcont $$ %v %w [Hc Hms] Hv
    iframe Hc Hms
    ipureintro
    exact hin

end Refl
end Simuliris.SimuLang.NaInv
