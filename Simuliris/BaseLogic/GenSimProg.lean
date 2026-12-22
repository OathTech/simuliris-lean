/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/base_logic/gen_sim_prog.v at 669e5f6.
-/
module

public import Iris.Algebra.Agree
public import Iris.Algebra.Heap
public import Iris.Instances.IProp
public import Iris.ProofMode
public import Simuliris.Iris.SubG
public import Simuliris.Std.Countable
public import Simuliris.Std.FiniteMap
public import Simuliris.Std.Seal

/-! Agreement on programs and persistent tokens for individual functions. -/

@[expose] public section

namespace Simuliris
open Stdpp Iris Iris.BI Iris.OFE Iris.COFE Iris.ORA BigSepM
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_progR]
protected abbrev GenProgR (F C : Type) [DecidableEq F] [Pos.Countable F] [Ord F] :=
  Agree (GMap F (DiscreteO C))

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_progGpreS]
class GenProgGpreS (GF : BundledGFunctors) (F C : Type) [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F] where
  genProgPreInG : ElemG GF (constOF (Simuliris.GenProgR F C))

attribute [rocq_alias simuliris.base_logic.gen_sim_prog.Build_gen_progGpreS] GenProgGpreS.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_pre_inG] GenProgGpreS.genProgPreInG
attribute [reducible, instance] GenProgGpreS.genProgPreInG

@[rocq_alias simuliris.base_logic.gen_sim_prog.«gen_progΣ»]
def genProgSig (F C : Type) [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F] : List GFunctor.{0,0,0} :=
  [⟨constOF (Simuliris.GenProgR F C)⟩]

@[instance, rocq_alias simuliris.base_logic.gen_sim_prog.«subG_gen_progΣ»]
opaque subG_genProgSig (GF : BundledGFunctors) (F C : Type) [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F]
    [SubG (genProgSig F C) GF] : GenProgGpreS GF F C := {
  genProgPreInG := SubG.elem (fs := genProgSig F C) 0 (Nat.zero_lt_succ 0)
}

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_progGS_named]
class GenProgGSNamed (F C : Type) (GF : BundledGFunctors) (genProgName : GName)
    [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F] where
  genProgPreNameG : GenProgGpreS GF F C

attribute [rocq_alias simuliris.base_logic.gen_sim_prog.GenProgGSNamed] GenProgGSNamed.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_preNameG] GenProgGSNamed.genProgPreNameG
attribute [reducible, instance] GenProgGSNamed.genProgPreNameG

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_sim_progGS]
class GenSimProgGS (F Cₜ Cₛ : Type) (GF : BundledGFunctors) [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F] where
  genProgNameTarget : GName
  genProgNameSource : GName
  genProgInGSource : GenProgGSNamed F Cₛ GF genProgNameSource
  genProgInGTarget : GenProgGSNamed F Cₜ GF genProgNameTarget

attribute [rocq_alias simuliris.base_logic.gen_sim_prog.GenSimProgG] GenSimProgGS.mk
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_name_target] GenSimProgGS.genProgNameTarget
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_name_source] GenSimProgGS.genProgNameSource
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_inG_source] GenSimProgGS.genProgInGSource
attribute [rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_inG_target] GenSimProgGS.genProgInGTarget
attribute [reducible, instance] GenSimProgGS.genProgInGSource
-- Rocq uses the last projection when both body types coincide.
attribute [reducible, instance default + 1] GenSimProgGS.genProgInGTarget

section Definitions
variable {F : Type} [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F]
    {genProgName : GName} {C : Type} {GF : BundledGFunctors}
    [hG : GenProgGSNamed F C GF genProgName]

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_prog]
def hasProg (p : GMap F C) : IProp GF :=
  iOwn (E := hG.genProgPreNameG.genProgPreInG) genProgName
    (toAgree (GMap.fmap DiscreteO.mk p))

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_def]
def hasFunDef (fname : F) (K : C) : IProp GF :=
  iprop(∃ P : GMap F C, ⌜P[fname]? = some K⌝ ∗ hasProg (hG := hG) P)

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_aux]
opaque hasFunAux : Seal (hasFunDef (hG := hG)) := ⟨_, rfl⟩

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun]
def hasFun := (hasFunAux (hG := hG)).unseal

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_eq]
theorem hasFun_eq : hasFun (hG := hG) = hasFunDef (hG := hG) :=
  (hasFunAux (hG := hG)).seal_eq

end Definitions

section GenProg
variable {F C : Type} {genProgName : GName} {GF : BundledGFunctors}
    [DecidableEq F] [Pos.Countable F] [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F]
    [hG : GenProgGSNamed F C GF genProgName]

local notation:65 f:66 " @ₚ " K:66 => hasFun (hG := hG) f K

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_prog_persistent]
instance hasProg_persistent (p : GMap F C) : Persistent (hasProg (hG := hG) p) := by
  unfold hasProg
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_timeless]
instance hasFun_timeless (f : F) (K : C) : Timeless (f @ₚ K) := by
  rw [hasFun_eq]
  unfold hasFunDef hasProg
  refine @BI.exists_timeless _ _ _ _ fun P => ?_
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_persistent]
instance hasFun_persistent (f : F) (K : C) : Persistent (f @ₚ K) := by
  rw [hasFun_eq]
  unfold hasFunDef
  infer_instance

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_prog_agree]
theorem hasProg_agree (p₁ p₂ : GMap F C) :
    ⊢ hasProg (hG := hG) p₁ -∗ hasProg (hG := hG) p₂ -∗ ⌜p₁ = p₂⌝ := by
  unfold hasProg
  iintro Hp₁ Hp₂
  icombine Hp₁ Hp₂ gives %hval
  ipureintro
  exact GMap.fmap_injective (fun _ _ h => DiscreteO.eqv_inj h)
    (toAgree_op_valid_iff_eq.mp hval)

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_fun_agree]
theorem hasFun_agree (f : F) (K₁ K₂ : C) :
    ⊢ f @ₚ K₁ -∗ f @ₚ K₂ -∗ ⌜K₁ = K₂⌝ := by
  rw [hasFun_eq]
  unfold hasFunDef
  iintro ⟨%p₁, %hK₁, Hp₁⟩ ⟨%p₂, %hK₂, Hp₂⟩
  ihave %he := hasProg_agree (hG := hG) p₁ p₂ $$ Hp₁ Hp₂
  subst p₂
  ipureintro
  exact Option.some.inj (hK₁.symm.trans hK₂)

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_prog_has_fun_agree]
theorem hasProg_hasFun_agree (p : GMap F C) (f : F) (K : C) :
    ⊢ hasProg (hG := hG) p -∗ f @ₚ K -∗ ⌜p[f]? = some K⌝ := by
  rw [hasFun_eq]
  unfold hasFunDef
  iintro Hp ⟨%p₂, %hK₂, Hp₂⟩
  ihave %he := hasProg_agree (hG := hG) p p₂ $$ Hp Hp₂
  subst p₂
  ipureintro
  exact hK₂

@[rocq_alias simuliris.base_logic.gen_sim_prog.has_prog_all_funs]
theorem hasProg_all_funs (p : GMap F C) :
    ⊢ hasProg (hG := hG) p -∗ [∗map] f ↦ K ∈ p, f @ₚ K := by
  apply entails_wand
  refine intuitionistic_alias.trans (bigSepM_intro ?_)
  intro f K hf
  rw [hasFun_eq]
  unfold hasFunDef
  iintro #Hp
  iexists p
  iframe Hp
  ipureintro
  exact hf

end GenProg

variable {F : Type} [DecidableEq F] [Pos.Countable F]
    [Ord F] [Std.TransOrd F] [Std.LawfulEqOrd F] {GF : BundledGFunctors}

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_prog_init_names]
theorem genProg_init_names {C : Type} [pre : GenProgGpreS GF F C] (p : GMap F C) :
    ⊢ |==> ∃ γp : GName,
      let hG : GenProgGSNamed F C GF γp := ⟨pre⟩
      hasProg (hG := hG) p := by
  imod iOwn_alloc (E := pre.genProgPreInG) (toAgree (GMap.fmap DiscreteO.mk p))
    Agree.toAgree_valid with ⟨%γ, #Hown⟩
  iexists γ
  imodintro
  unfold hasProg
  iexact Hown

@[rocq_alias simuliris.base_logic.gen_sim_prog.gen_sim_prog_init]
theorem genSimProg_init {Cₜ : Type} [preₜ : GenProgGpreS GF F Cₜ]
    {Cₛ : Type} [preₛ : GenProgGpreS GF F Cₛ] (Pₜ : GMap F Cₜ) (Pₛ : GMap F Cₛ) :
    ⊢ |==> ∃ gs : GenSimProgGS F Cₜ Cₛ GF,
      hasProg (hG := gs.genProgInGTarget) Pₜ ∗ hasProg (hG := gs.genProgInGSource) Pₛ := by
  imod genProg_init_names Pₜ with ⟨%γt, Ht⟩
  imod genProg_init_names Pₛ with ⟨%γs, Hs⟩
  iexists (⟨γt, γs, ⟨preₛ⟩, ⟨preₜ⟩⟩ : GenSimProgGS F Cₜ Cₛ GF)
  imodintro
  iframe

end Simuliris
