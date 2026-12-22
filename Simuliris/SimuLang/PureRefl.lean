/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/pure_refl.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.GenValRel
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenRefl
public import Simuliris.SimuLang.Globalbij

/-! Reflexivity for pure SimuLang expressions. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Iris Iris.BI BigSepL2

section LogRel
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
variable (R : Loc → Loc → IProp GF) [∀ t s, Persistent (R t s)]
variable (threadOwn : ThreadId → IProp GF)
local stepindex Nat
local bi (IProp GF)
local notation "vrel" => genValRel R
local notation "lrel" => genLogRel (Λ := simpLang) vrel threadOwn

/-- Global names are pure here. Their interpretation still needs the
global bijection in the invariant. -/
@[rocq_alias simuliris.simulang.pure_refl.pure_expr_head_wf]
def pureExprHeadWf : ExprHead → Prop
  | .val v => ValWf v
  | .var _ | .globalVar _ | .let_ _ | .unOp _ | .binOp _ | .ite | .while_
  | .pair | .fst | .snd | .injL | .injR | .match_ _ _ => True
  | _ => False

@[rocq_alias simuliris.simulang.pure_refl.pure_log_rel_structural]
theorem pure_logRel_structural (hf : LocRelFuncLaw R) (hi : LocRelInjLaw R)
    (ho : LocRelOffsetLaw R) (hg : SHeapInvContainsGlobalbij R) :
    LogRelStructural R threadOwn pureExprHeadWf := by
  intro t s
  dsimp only
  intro hw he
  cases t <;> cases s <;> cases he
  all_goals
    simp only [exprSplitHead, pureExprHeadWf] at hw
    try contradiction
  all_goals
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
    first
    | iintro ⟨IH, IH₁, IH₂⟩
    | iintro ⟨IH, IH₁⟩
    | iintro IH
  · iapply logRel_val
    iapply valWf_sound R _ hw
  · iapply logRel_var
  · iapply logRel_global_var R threadOwn _ hg
  · iapply logRel_let $$ IH IH₁
  · iapply logRel_unOp $$ IH
  · iapply logRel_binOp R threadOwn _ _ _ _ _ hf hi ho $$ IH IH₁
  · iapply logRel_if $$ IH IH₁ IH₂
  · iapply logRel_while $$ IH IH₁
  · iapply logRel_pair $$ IH IH₁
  · iapply logRel_fst $$ IH
  · iapply logRel_snd $$ IH
  · iapply logRel_injL $$ IH
  · iapply logRel_injR $$ IH
  · iapply logRel_match $$ IH IH₁ IH₂

end LogRel
end Simuliris.SimuLang
