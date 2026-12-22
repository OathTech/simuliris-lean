/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/heapbij.v at 669e5f6.
-/
module

public import Iris.Algebra.Lib.SetBij
public import Iris.ProofMode
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.GhostMap
public import Iris.Instances.Lib.SetBij
public import Simuliris.Std.FiniteMapDom
public import Simuliris.Std.ProdOrder
public import Simuliris.Iris.BigSepList
public import Simuliris.BaseLogic.GenSimHeap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.GenValRel
public import Simuliris.SimuLang.PrimitiveLaws

/-! A partial bijection between target and source heap blocks.
A location relation additionally requires equal offsets. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang GMap Iris Iris.BI Iris.Std Iris.Algebra BigSepL2 BigSepL BigSepS BigSepM
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.heapbij.heapbijGS]
class HeapBijGS (GF : BundledGFunctors) where
  heapbijG_bijG : SetBijG GF Block Block (GSet (Block × Block))
  heapbijG_bijName : GName

attribute [rocq_alias simuliris.simulang.heapbij.HeapBijGS] HeapBijGS.mk
attribute [rocq_alias simuliris.simulang.heapbij.heapbijG_bijG] HeapBijGS.heapbijG_bijG
attribute [rocq_alias simuliris.simulang.heapbij.heapbijG_bij_name] HeapBijGS.heapbijG_bijName
attribute [reducible, instance] HeapBijGS.heapbijG_bijG

@[rocq_alias simuliris.simulang.heapbij.heapbijGpreS]
class HeapBijGpreS (GF : BundledGFunctors) where
  sbijPreProgG : SetBijG GF Block Block (GSet (Block × Block))

attribute [rocq_alias simuliris.simulang.heapbij.HeapBijGpreS] HeapBijGpreS.mk
attribute [rocq_alias simuliris.simulang.heapbij.sbij_pre_progG] HeapBijGpreS.sbijPreProgG
attribute [reducible, instance] HeapBijGpreS.sbijPreProgG

@[rocq_alias simuliris.simulang.heapbij.«heapbijΣ»]
def heapbijSig : List GFunctor.{0,0,0} :=
  [⟨constOF (SetBij (GSet (Block × Block)))⟩]

@[instance, rocq_alias simuliris.simulang.heapbij.«subG_heapbijΣ»]
opaque subG_heapbijSig (GF : BundledGFunctors) [SubG heapbijSig GF] : HeapBijGpreS GF := {
  sbijPreProgG := ⟨SubG.elem (fs := heapbijSig) 0 (Nat.zero_lt_succ 0)⟩
}

section Definitions
variable {GF : BundledGFunctors} [hb : HeapBijGS GF]

@[rocq_alias simuliris.simulang.heapbij.heapbij_auth]
def heapbijAuth (L : GSet (Block × Block)) : IProp GF :=
  set_bij_own_auth hb.heapbijG_bijName (.own 1) L

@[rocq_alias simuliris.simulang.heapbij.block_rel]
def blockRel (bₜ bₛ : Block) : IProp GF :=
  set_bij_own_elem hb.heapbijG_bijName bₜ bₛ

end Definitions

@[rocq_alias simuliris.simulang.heapbij.loc_rel]
def locRel {GF : BundledGFunctors} [HeapBijGS GF] (lₜ lₛ : Loc) : IProp GF :=
  iprop(blockRel lₜ.block lₛ.block ∗ ⌜lₜ.idx = lₛ.idx⌝)

scoped infix:50 " ↔h " => locRel
local notation "vrel" => genValRel locRel

section Laws
variable {GF : BundledGFunctors} [HeapBijGS GF]

@[rocq_alias simuliris.simulang.heapbij.block_rel_persistent]
instance blockRel_persistent (bₜ bₛ : Block) : Persistent (PROP := IProp GF) (blockRel bₜ bₛ) := by
  unfold blockRel
  infer_instance

@[rocq_alias simuliris.simulang.heapbij.loc_rel_persistent]
instance locRel_persistent (lₜ lₛ : Loc) : Persistent (PROP := IProp GF) (lₜ ↔h lₛ) := by
  unfold locRel
  infer_instance

@[rocq_alias simuliris.simulang.heapbij.heapbij_agree]
theorem heapbij_agree (t₁ t₂ s₁ s₂ : Block) :
    ⊢ blockRel t₁ s₁ -∗ blockRel t₂ s₂ -∗ ⌜t₁ = t₂ ↔ s₁ = s₂⌝ := by
  unfold blockRel
  iintro H₁ H₂
  iapply set_bij_own_elem_agree $$ [$H₁ $H₂]

@[rocq_alias simuliris.simulang.heapbij.heapbij_loc_agree]
theorem heapbij_loc_agree (t₁ t₂ s₁ s₂ : Loc) :
    ⊢ t₁ ↔h s₁ -∗ t₂ ↔h s₂ -∗ ⌜t₁ = t₂ ↔ s₁ = s₂⌝ := by
  unfold locRel
  iintro ⟨H₁, %h₁⟩ ⟨H₂, %h₂⟩
  ihave %ha := heapbij_agree $$ H₁ H₂
  ipureintro
  cases t₁
  cases t₂
  cases s₁
  cases s₂
  simp_all

@[rocq_alias simuliris.simulang.heapbij.heapbij_func]
theorem heapbij_func (t s₁ s₂ : Block) :
    ⊢ blockRel t s₁ -∗ blockRel t s₂ -∗ ⌜s₁ = s₂⌝ := by
  iintro H₁ H₂
  ihave %ha := heapbij_agree $$ H₁ H₂
  ipureintro
  exact ha.mp rfl

@[rocq_alias simuliris.simulang.heapbij.heapbij_loc_func]
theorem heapbij_loc_func (t s₁ s₂ : Loc) :
    ⊢ t ↔h s₁ -∗ t ↔h s₂ -∗ ⌜s₁ = s₂⌝ := by
  iintro H₁ H₂
  ihave %ha := heapbij_loc_agree $$ H₁ H₂
  ipureintro
  exact ha.mp rfl

@[rocq_alias simuliris.simulang.heapbij.heapbij_inj]
theorem heapbij_inj (s t₁ t₂ : Block) :
    ⊢ blockRel t₁ s -∗ blockRel t₂ s -∗ ⌜t₁ = t₂⌝ := by
  iintro H₁ H₂
  ihave %ha := heapbij_agree $$ H₁ H₂
  ipureintro
  exact ha.mpr rfl

@[rocq_alias simuliris.simulang.heapbij.heapbij_loc_inj]
theorem heapbij_loc_inj (s t₁ t₂ : Loc) :
    ⊢ t₁ ↔h s -∗ t₂ ↔h s -∗ ⌜t₁ = t₂⌝ := by
  iintro H₁ H₂
  ihave %ha := heapbij_loc_agree $$ H₁ H₂
  ipureintro
  exact ha.mpr rfl

@[rocq_alias simuliris.simulang.heapbij.heapbij_loc_shift]
theorem heapbij_loc_shift (lₜ lₛ : Loc) (i : Int) :
    ⊢ lₜ ↔h lₛ -∗ (lₜ +ₗ i) ↔h (lₛ +ₗ i) := by
  unfold locRel
  iintro ⟨H, %heq⟩
  simp only [locAdd_block]
  iframe H
  ipureintro
  simp [locAdd, heq]

end Laws

section Allocation
variable {GF : BundledGFunctors} [bij : HeapBijGS GF] [gs : SHeapGS GF]

/-- A block contributes a pair of equally indexed lists. The predicate
records which fraction (if any) is currently held at each offset. -/
@[rocq_alias simuliris.simulang.heapbij.alloc_rel]
def allocRel (bₜ bₛ : Block) (P : Loc → Loc → Option Qp → Prop) : IProp GF :=
  iprop(∃ (n : Option Nat) (vsₜ vsₛ : List Val),
    ⌜vsₜ.length = n.getD 0⌝ ∗
    ⌜blockIsDyn bₜ ↔ blockIsDyn bₛ⌝ ∗
    ([∗list] i ↦ t;s ∈ vsₜ;vsₛ,
      ∃ (st : LockState) (q : Option Qp),
        ⌜P ⟨bₜ, i⟩ ⟨bₛ, i⟩ q⌝ ∗ vrel t s ∗
        (match q with
         | some r => iprop(Loc.mk bₜ i ↦t[st]{r} t ∗ Loc.mk bₛ i ↦s[st]{r} s)
         | none => iprop(True))) ∗
    targetBlockSize ⟨bₜ, 0⟩ n ∗ sourceBlockSize ⟨bₛ, 0⟩ n)

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_mono]
theorem allocRel_mono (P' P : Loc → Loc → Option Qp → Prop) (bₜ bₛ : Block)
    (hp : ∀ q o, P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q → P' ⟨bₜ, o⟩ ⟨bₛ, o⟩ q) :
    ⊢ allocRel bₜ bₛ P -∗ allocRel bₜ bₛ P' := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Halloc⟩
  iexists n, vsₜ, vsₛ
  iframe Halloc
  isplitr
  · ipureintro
    exact hlen
  isplitr
  · ipureintro
    exact hb
  iapply bigSepL2_impl $$ Hvs
  iintro !> %i %t %s %_ %_ ⟨%st, %q, %h, Hv, Hl⟩
  iexists st, q
  iframe Hv Hl
  ipureintro
  exact hp _ _ h

local notation "hctxₛ" => heapCtx gs.sheapG_heapSource
local notation "hctxₜ" => heapCtx gs.sheapG_heapTarget

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_read]
theorem allocRel_read (b : Bool) (bₜ bₛ : Block) (σₛ σₜ : State) (o : Int)
    (v : Val) (st : LockState) (P : Loc → Loc → Option Qp → Prop)
    (hl : σₛ.heap[Loc.mk bₛ o]? = some (st, v))
    (hp : ∀ q, P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q → ∃ q', q = some q' ∧ if b then q' = 1 else True) :
    ⊢ allocRel bₜ bₛ P -∗ hctxₛ σₛ -∗ hctxₜ σₜ -∗
      ∃ st' v', ⌜σₜ.heap[Loc.mk bₜ o]? = some (st', v')⌝ ∗
        ⌜if b then st' = st else match st with
          | .read _ => ∃ n, st' = .read n
          | .write => st' = .write⌝ ∗ vrel v' v := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hσₛ Hσₜ
  ihave %hlen' := bigSepL2_length $$ Hvs
  ihave %hlook := heapBlockSize_lookup gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ ⟨bₛ, o⟩
    (st, v) n 1 hl rfl $$ Hσₛ Haₛ
  obtain ⟨i, hi, he⟩ := hlook
  rw [mk_locAdd] at he
  have ho := (Loc.mk.inj he).2
  subst o
  have hs : i < vsₛ.length := by omega
  have ht : i < vsₜ.length := by omega
  obtain ⟨s, hs⟩ : ∃ s, vsₛ[i]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
  obtain ⟨t, ht⟩ : ∃ t, vsₜ[i]? = some t := ⟨_, List.getElem?_eq_getElem ht⟩
  icases bigSepL2_insert_acc ht hs $$ Hvs with ⟨⟨%st₀, %q, %hq, Hv, Hl⟩, -⟩
  obtain ⟨r, rfl, hr⟩ := hp q hq
  icases Hl with ⟨Hlₜ, Hlₛ⟩
  cases b
  case true =>
    change r = 1 at hr
    subst r
    ihave %hlₛ := heap_read_st_1 gs.sheapG_heapSource $$ Hσₛ Hlₛ
    ihave %hlₜ := heap_read_st_1 gs.sheapG_heapTarget $$ Hσₜ Hlₜ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hlₛ.symm.trans hl))
    iexists st₀, t
    iframe Hv
    isplit <;> ipureintro
    · exact hlₜ
    · rfl
  case false =>
    ihave %hlₛ := heap_read_st gs.sheapG_heapSource $$ Hσₛ Hlₛ
    ihave %hlₜ := heap_read_st gs.sheapG_heapTarget $$ Hσₜ Hlₜ
    obtain ⟨ns, hls⟩ := hlₛ
    obtain ⟨nt, hlt⟩ := hlₜ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hls.symm.trans hl))
    iexists (match (generalizing := false) st₀ with
      | .read n => LockState.read (n + nt)
      | .write => LockState.write), t
    iframe Hv
    isplit <;> ipureintro
    · exact hlt
    · cases st₀ <;> simp

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_write]
theorem allocRel_write (bₜ bₛ : Block) (σₛ σₜ : State) (o : Int) (v : Val)
    (st st' : LockState) (vₛ' vₜ' : Val) (P : Loc → Loc → Option Qp → Prop)
    (hl : σₛ.heap[Loc.mk bₛ o]? = some (st, v))
    (hp : ∀ q, P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q → q = some 1) :
    ⊢ allocRel bₜ bₛ P -∗ hctxₛ σₛ -∗ hctxₜ σₜ -∗ vrel vₜ' vₛ' ==∗
      allocRel bₜ bₛ P ∗
      hctxₛ (stateUpdHeap (·.insert ⟨bₛ, o⟩ (st', vₛ')) σₛ) ∗
      hctxₜ (stateUpdHeap (·.insert ⟨bₜ, o⟩ (st', vₜ')) σₜ) := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hσₛ Hσₜ Hval
  ihave %hlen' := bigSepL2_length $$ Hvs
  ihave %hlook := heapBlockSize_lookup gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ ⟨bₛ, o⟩
    (st, v) n 1 hl rfl $$ Hσₛ Haₛ
  obtain ⟨i, hi, he⟩ := hlook
  rw [mk_locAdd] at he
  have ho := (Loc.mk.inj he).2
  subst o
  have hs : i < vsₛ.length := by omega
  have ht : i < vsₜ.length := by omega
  obtain ⟨s, hs⟩ : ∃ s, vsₛ[i]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
  obtain ⟨t, ht⟩ : ∃ t, vsₜ[i]? = some t := ⟨_, List.getElem?_eq_getElem ht⟩
  icases bigSepL2_insert_acc ht hs $$ Hvs with ⟨⟨%st₀, %q, %hq, -, Hl⟩, Hclose⟩
  have heq := hp q hq
  subst q
  icases Hl with ⟨Hlₜ, Hlₛ⟩
  ihave %hlₛ := heap_read_st_1 gs.sheapG_heapSource $$ Hσₛ Hlₛ
  ihave %hlₜ := heap_read_st_1 gs.sheapG_heapTarget $$ Hσₜ Hlₜ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hlₛ.symm.trans hl))
  imod heap_write gs.sheapG_heapSource _ _ s vₛ' _ st' $$ Hσₛ Hlₛ with ⟨Hσₛ, Hlₛ⟩
  imod heap_write gs.sheapG_heapTarget _ _ t vₜ' _ st' $$ Hσₜ Hlₜ with ⟨Hσₜ, Hlₜ⟩
  imodintro
  iframe Hσₛ Hσₜ
  iexists n, vsₜ.set i vₜ', vsₛ.set i vₛ'
  iframe Haₜ Haₛ
  isplitr
  · ipureintro
    simpa only [List.length_set] using hlen
  isplitr
  · ipureintro
    exact hb
  iapply Hclose
  iexists st', (some (1 : Qp))
  iframe Hval
  isplitr
  · ipureintro
    exact hq
  dsimp only
  iframe Hlₜ Hlₛ

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_free]
theorem allocRel_free (bₜ bₛ : Block) (n : Int) (σₛ σₜ : State) (o : Int)
    (P : Loc → Loc → Option Qp → Prop) (hn : 0 < n) (hd : blockIsDyn bₛ)
    (hr : ∀ m : Int, σₛ.heap[Loc.mk bₛ o +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n)
    (hp : ∀ q k, 0 ≤ k ∧ k < n → P (Loc.mk bₜ o +ₗ k) (Loc.mk bₛ o +ₗ k) q → q = some 1) :
    ⊢ allocRel bₜ bₛ P -∗ hctxₛ σₛ -∗ hctxₜ σₜ ==∗
      ⌜blockIsDyn bₜ⌝ ∗
      ⌜∀ m : Int, σₜ.heap[Loc.mk bₜ o +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n⌝ ∗
      allocRel bₜ bₛ P ∗
      hctxₛ (stateUpdHeap (freeMem ⟨bₛ, o⟩ n.toNat) σₛ) ∗
      hctxₜ (stateUpdHeap (freeMem ⟨bₜ, o⟩ n.toNat) σₜ) := by
  unfold allocRel
  iintro ⟨%n', %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hσₛ Hσₜ
  ihave %heqlen := bigSepL2_length $$ Hvs
  ihave %hinj := heapBlockSize_inj gs.sheapG_heapSource n ⟨bₛ, o⟩ ⟨bₛ, 0⟩ n' σₛ hn hr rfl $$ Hσₛ Haₛ
  obtain ⟨rfl, heq⟩ := hinj
  have ho := (Loc.mk.inj heq).2
  subst o
  change vsₜ.length = n.toNat at hlen
  have hdt := hb.mpr hd
  ihave Hvec : ∃ sts, Loc.mk bₜ 0 ↦t∗[sts] vsₜ ∗ Loc.mk bₛ 0 ↦s∗[sts] vsₛ $$ [Hvs]
  · icases bigSepL2_exist vsₜ vsₛ _ $$ Hvs with ⟨%sts, %hsts, Hvs⟩
    iexists sts
    unfold targetPointstoVecSt sourcePointstoVecSt heapPointstoVecSt
    rw [(bigSepL2_to_sepL_right sts vsₜ _ hsts).to_eq,
        (bigSepL2_to_sepL_right sts vsₛ _ (hsts.trans heqlen)).to_eq]
    iapply (bigSepL2_sepL.mp.trans and_elim_r)
    iapply bigSepL2_impl $$ Hvs
    iintro !> %k %x %y %ht %_ ⟨%st, %hs, %q, %hrel, -, Hl⟩
    have hk := (List.getElem?_eq_some_iff.mp ht).choose
    have hq := hp q k (by omega) (by simpa only [mk_locAdd] using hrel)
    subst q
    icases Hl with ⟨Hlₜ, Hlₛ⟩
    simp only [mk_locAdd]
    isplitl [Hlₜ]
    · iexists st
      iframe Hlₜ
      ipureintro
      exact hs
    · iexists st
      iframe Hlₛ
      ipureintro
      exact hs
  icases Hvec with ⟨%sts, Hlₜ, Hlₛ⟩
  imod heap_free gs.sheapG_heapTarget σₜ ⟨bₜ, 0⟩ vsₜ n sts (by omega) hdt
    $$ Hσₜ Hlₜ [Haₜ] with ⟨%_, %hlookup, Haₜ, Hσₜ⟩
  · rw [hlen]
    iexact Haₜ
  imod heap_free gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ vsₛ n sts (by omega) hd
    $$ Hσₛ Hlₛ [Haₛ] with ⟨%_, %_, Haₛ, Hσₛ⟩
  · rw [← heqlen, hlen]
    iexact Haₛ
  imodintro
  iframe Hσₛ Hσₜ
  isplitr
  · ipureintro
    exact hdt
  isplitr
  · ipureintro
    exact hlookup
  iexists (none : Option Nat), ([] : List Val), ([] : List Val)
  iframe Haₜ Haₛ
  isplitr
  · ipureintro
    rfl
  isplitr
  · ipureintro
    exact hb
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_P_holds]
theorem allocRel_P_holds (P : Loc → Loc → Option Qp → Prop) (bₜ bₛ : Block)
    (σₛ : State) (o : Int) (x : LockState × Val) (hl : σₛ.heap[Loc.mk bₛ o]? = some x) :
    ⊢ allocRel bₜ bₛ P -∗ hctxₛ σₛ -∗ ⌜∃ q, P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q⌝ := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hσₛ
  ihave %hlen' := bigSepL2_length $$ Hvs
  ihave %hlook := heapBlockSize_lookup gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ ⟨bₛ, o⟩
    x n 1 hl rfl $$ Hσₛ Haₛ
  obtain ⟨i, hi, he⟩ := hlook
  rw [mk_locAdd] at he
  have ho := (Loc.mk.inj he).2
  subst o
  have hs : i < vsₛ.length := by omega
  have ht : i < vsₜ.length := by omega
  obtain ⟨s, hs⟩ : ∃ s, vsₛ[i]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
  obtain ⟨t, ht⟩ : ∃ t, vsₜ[i]? = some t := ⟨_, List.getElem?_eq_getElem ht⟩
  icases bigSepL2_insert_acc ht hs $$ Hvs with ⟨⟨%_, %q, %hq, -⟩, -⟩
  ipureintro
  exact ⟨q, hq⟩

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_remove_frac]
theorem allocRel_remove_frac (P' P : Loc → Loc → Option Qp → Prop) (q₁ : Qp)
    (q₂ : Option Qp) (qd : Qp) (bₜ bₛ : Block) (σₛ : State) (o : Int) (vₛ : Val) (st : Nat)
    (hl : σₛ.heap[Loc.mk bₛ o]? = some (.read st, vₛ))
    (hq₁ : ∀ q, P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q → q = some q₁)
    (hq₂ : P' ⟨bₜ, o⟩ ⟨bₛ, o⟩ q₂)
    (hsame : ∀ q o', o ≠ o' → P ⟨bₜ, o'⟩ ⟨bₛ, o'⟩ q → P' ⟨bₜ, o'⟩ ⟨bₛ, o'⟩ q)
    (hdiff : match (generalizing := false) q₂ with | some r => q₁ = qd + r | none => q₁ = qd)
    (hst : q₂ = none → st = 0) :
    ⊢ allocRel bₜ bₛ P -∗ hctxₛ σₛ ==∗ ∃ vₜ,
      Loc.mk bₜ o ↦t{qd} vₜ ∗ Loc.mk bₛ o ↦s{qd} vₛ ∗ vrel vₜ vₛ ∗
      allocRel bₜ bₛ P' ∗ hctxₛ σₛ := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hσₛ
  ihave %hlen' := bigSepL2_length $$ Hvs
  ihave %hlook := heapBlockSize_lookup gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ ⟨bₛ, o⟩
    (.read st, vₛ) n 1 hl rfl $$ Hσₛ Haₛ
  obtain ⟨i, hi, he⟩ := hlook
  rw [mk_locAdd] at he
  have ho := (Loc.mk.inj he).2
  subst o
  have hs : i < vsₛ.length := by omega
  have ht : i < vsₜ.length := by omega
  obtain ⟨s, hs⟩ : ∃ s, vsₛ[i]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
  obtain ⟨t, ht⟩ : ∃ t, vsₜ[i]? = some t := ⟨_, List.getElem?_eq_getElem ht⟩
  icases (bigSepL2_take_drop_middle ht hs).mp $$ Hvs with ⟨Hleft, Hl, Hright⟩
  icases Hl with ⟨%st₀, %q, %hp, #Hv, Hp⟩
  have heq := hq₁ q hp
  subst q
  icases Hp with ⟨Hlₜ, Hlₛ⟩
  ihave %hread := heap_read_st gs.sheapG_heapSource $$ Hσₛ Hlₛ
  obtain ⟨nf, hread⟩ := hread
  rw [hl] at hread
  cases st₀ with
  | write => simp at hread
  | read m =>
    obtain ⟨hst', he⟩ := Prod.mk.inj (Option.some.inj hread)
    have hsum := LockState.read.inj hst'
    subst vₛ
    cases q₂ with
    | some r =>
      change q₁ = qd + r at hdiff
      icases (heapPointsto_split gs.sheapG_heapTarget _ m q₁ 0 qd m r t
        (Nat.zero_add _).symm hdiff).mp $$ Hlₜ with ⟨Houtₜ, Ht⟩
      icases (heapPointsto_split gs.sheapG_heapSource _ m q₁ 0 qd m r s
        (Nat.zero_add _).symm hdiff).mp $$ Hlₛ with ⟨Houtₛ, Hs⟩
      imodintro
      iexists t
      iframe Houtₜ Houtₛ Hv Hσₛ
      iexists n, vsₜ, vsₛ
      iframe Haₜ Haₛ
      isplitr
      · ipureintro
        exact hlen
      isplitr
      · ipureintro
        exact hb
      iapply (bigSepL2_take_drop_middle ht hs).mpr
      isplitl [Hleft]
      · iapply bigSepL2_impl $$ Hleft
        iintro !> %j %x %y %hx %_ ⟨%st', %q', %hp, Hrest⟩
        iexists st', q'
        iframe Hrest
        ipureintro
        have hj := (List.getElem?_eq_some_iff.mp hx).choose
        rw [List.length_take] at hj
        exact hsame _ _ (by omega) hp
      isplitr [Hright]
      · iexists (LockState.read m), (some r)
        isplitr
        · ipureintro
          exact hq₂
        dsimp only
        iframe Hv Ht Hs
      · iapply bigSepL2_impl $$ Hright
        iintro !> %j %x %y %_ %_ ⟨%st', %q', %hp, Hrest⟩
        iexists st', q'
        iframe Hrest
        ipureintro
        exact hsame _ _ (by omega) hp
    | none =>
      change q₁ = qd at hdiff
      subst q₁
      have hm : m = 0 := by have := hst rfl; omega
      subst m
      imodintro
      iexists t
      iframe Hlₜ Hlₛ Hv Hσₛ
      iexists n, vsₜ, vsₛ
      iframe Haₜ Haₛ
      isplitr
      · ipureintro
        exact hlen
      isplitr
      · ipureintro
        exact hb
      iapply (bigSepL2_take_drop_middle ht hs).mpr
      isplitl [Hleft]
      · iapply bigSepL2_impl $$ Hleft
        iintro !> %j %x %y %hx %_ ⟨%st', %q', %hp, Hrest⟩
        iexists st', q'
        iframe Hrest
        ipureintro
        have hj := (List.getElem?_eq_some_iff.mp hx).choose
        rw [List.length_take] at hj
        exact hsame _ _ (by omega) hp
      isplitr [Hright]
      · iexists LockState.write, (none : Option Qp)
        isplitr
        · ipureintro
          exact hq₂
        iframe Hv
      · iapply bigSepL2_impl $$ Hright
        iintro !> %j %x %y %_ %_ ⟨%st', %q', %hp, Hrest⟩
        iexists st', q'
        iframe Hrest
        ipureintro
        exact hsame _ _ (by omega) hp

@[rocq_alias simuliris.simulang.heapbij.alloc_rel_add_frac]
theorem allocRel_add_frac (P' P : Loc → Loc → Option Qp → Prop) (q : Qp)
    (bₜ bₛ : Block) (σₛ : State) (o : Int) (vₛ vₜ : Val)
    (hq : ∀ q', P ⟨bₜ, o⟩ ⟨bₛ, o⟩ q' →
      P' ⟨bₜ, o⟩ ⟨bₛ, o⟩ (some (match q' with | some r => q + r | none => q)))
    (hsame : ∀ q o', o ≠ o' → P ⟨bₜ, o'⟩ ⟨bₛ, o'⟩ q → P' ⟨bₜ, o'⟩ ⟨bₛ, o'⟩ q) :
    ⊢ allocRel bₜ bₛ P -∗ Loc.mk bₜ o ↦t{q} vₜ -∗ Loc.mk bₛ o ↦s{q} vₛ -∗
      vrel vₜ vₛ -∗ hctxₛ σₛ ==∗ allocRel bₜ bₛ P' ∗ hctxₛ σₛ := by
  unfold allocRel
  iintro ⟨%n, %vsₜ, %vsₛ, %hlen, %hb, Hvs, Haₜ, Haₛ⟩ Hlₜ Hlₛ Hv Hσₛ
  ihave %hlen' := bigSepL2_length $$ Hvs
  ihave %hread := heap_read gs.sheapG_heapSource $$ Hσₛ Hlₛ
  obtain ⟨st, hl⟩ := hread
  ihave %hlook := heapBlockSize_lookup gs.sheapG_heapSource σₛ ⟨bₛ, 0⟩ ⟨bₛ, o⟩
    (.read st, vₛ) n 1 hl rfl $$ Hσₛ Haₛ
  obtain ⟨i, hi, he⟩ := hlook
  rw [mk_locAdd] at he
  have ho := (Loc.mk.inj he).2
  subst o
  have hs : i < vsₛ.length := by omega
  have ht : i < vsₜ.length := by omega
  obtain ⟨s, hs⟩ : ∃ s, vsₛ[i]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
  obtain ⟨t, ht⟩ : ∃ t, vsₜ[i]? = some t := ⟨_, List.getElem?_eq_getElem ht⟩
  icases (bigSepL2_take_drop_middle ht hs).mp $$ Hvs with ⟨Hleft, Hl, Hright⟩
  icases Hl with ⟨%st₀, %q₀, %hp₀, -, Hp⟩
  imodintro
  iframe Hσₛ
  iexists n, vsₜ.set i vₜ, vsₛ.set i vₛ
  iframe Haₜ Haₛ
  isplitr
  · ipureintro
    simpa only [List.length_set] using hlen
  isplitr
  · ipureintro
    exact hb
  iapply (bigSepL2_insert_take_drop vₜ vₛ (List.getElem?_eq_some_iff.mp ht).choose
    (List.getElem?_eq_some_iff.mp hs).choose).mpr
  isplitl [Hleft]
  · iapply bigSepL2_impl $$ Hleft
    iintro !> %j %x %y %hx %_ ⟨%st', %q', %hp, Hrest⟩
    iexists st', q'
    iframe Hrest
    ipureintro
    have hj := (List.getElem?_eq_some_iff.mp hx).choose
    rw [List.length_take] at hj
    exact hsame _ _ (by omega) hp
  isplitr [Hright]
  · iexists (match (generalizing := false) q₀ with | some _ => st₀ | none => LockState.read 0),
      (some (match (generalizing := false) q₀ with | some r => q + r | none => q))
    isplitr
    · ipureintro
      exact hq _ hp₀
    iframe Hv
    cases q₀ with
    | none =>
      dsimp only
      iframe Hlₜ Hlₛ
    | some r =>
      dsimp only
      icases Hp with ⟨Hpₜ, Hpₛ⟩
      ihave %heₜ := heapPointsto_agree gs.sheapG_heapTarget $$ [$Hpₜ $Hlₜ]
      ihave %heₛ := heapPointsto_agree gs.sheapG_heapSource $$ [$Hpₛ $Hlₛ]
      subst t s
      isplitl [Hlₜ Hpₜ]
      · iapply heapPointsto_combine_0 gs.sheapG_heapTarget $$ Hlₜ Hpₜ
      · iapply heapPointsto_combine_0 gs.sheapG_heapSource $$ Hlₛ Hpₛ
  · iapply bigSepL2_impl $$ Hright
    iintro !> %j %x %y %_ %_ ⟨%st', %q', %hp, Hrest⟩
    iexists st', q'
    iframe Hrest
    ipureintro
    exact hsame _ _ (by omega) hp

@[rocq_alias simuliris.simulang.heapbij.heapbij_interp]
def heapbijInterp (L : GSet (Block × Block)) (P : Loc → Loc → Option Qp → Prop) : IProp GF :=
  iprop(heapbijAuth L ∗ [∗set] p ∈ L, allocRel p.1 p.2 P)

end Allocation

@[rocq_alias simuliris.simulang.heapbij.heapbij_init]
theorem heapbij_init {GF : BundledGFunctors} [pre : HeapBijGpreS GF] [SHeapGS GF]
    (P : Loc → Loc → Option Qp → Prop) :
    ⊢ |==> ∃ hb : HeapBijGS GF, heapbijInterp (bij := hb) ∅ P := by
  imod set_bij_own_alloc (∅ : GSet (Block × Block)) SetBijective.empty with ⟨%γ, Hbij, -⟩
  imodintro
  iexists (⟨pre.sbijPreProgG, γ⟩ : HeapBijGS GF)
  unfold heapbijInterp heapbijAuth
  iframe Hbij
  iapply bigSepS_empty.mpr
  itrivial

section Laws
variable {GF : BundledGFunctors} [hb : HeapBijGS GF] [gs : SHeapGS GF]

@[rocq_alias simuliris.simulang.heapbij.heapbij_access]
theorem heapbij_access (L : GSet (Block × Block)) (P : Loc → Loc → Option Qp → Prop)
    (bₜ bₛ : Block) :
    ⊢ heapbijInterp L P -∗ blockRel bₜ bₛ -∗
      ⌜(bₜ, bₛ) ∈ L⌝ ∗ allocRel bₜ bₛ P ∗
      (∀ P' : Loc → Loc → Option Qp → Prop,
        ⌜∀ bₜ' bₛ' o q, bₜ' ≠ bₜ → bₛ' ≠ bₛ → P ⟨bₜ', o⟩ ⟨bₛ', o⟩ q → P' ⟨bₜ', o⟩ ⟨bₛ', o⟩ q⌝ -∗
        allocRel bₜ bₛ P' -∗ heapbijInterp L P') := by
  unfold heapbijInterp heapbijAuth blockRel
  iintro ⟨Hauth, Hheap⟩ Hrel
  ihave %hin := set_bij_elem_of bₜ bₛ $$ [$Hauth $Hrel]
  icases (bigSepS_delete hin).mp $$ Hheap with ⟨He, Hheap⟩
  ihave %hvalid := set_bij_own_valid $$ Hauth
  iframe He
  isplitr
  · ipureintro
    exact hin
  iintro %P' %hp Halloc
  iframe Hauth
  iapply (bigSepS_delete hin).mpr
  iframe Halloc
  iapply bigSepS_impl $$ Hheap
  iintro !> %p %hin' Ha
  obtain ⟨t, s⟩ := p
  iapply allocRel_mono P' P t s ?_ $$ Ha
  intro q o h
  obtain ⟨hm, hn⟩ := LawfulSet.mem_diff.mp hin'
  have he := SetBijective.eq_iff hvalid.2 hm hin
  rw [LawfulSet.mem_singleton] at hn
  exact hp t s o q (fun ht => hn (Prod.ext ht (he.mp ht)))
    (fun hs => hn (Prod.ext (he.mpr hs) hs)) h

@[rocq_alias simuliris.simulang.heapbij.heapbij_insertN]
theorem heapbij_insertN (L : GSet (Block × Block)) (lₜ lₛ : Loc) (vₜ vₛ : List Val)
    (n : Nat) (P : Loc → Loc → Option Qp → Prop)
    (_hn : n > 0) (hs : vₛ.length = n) (ht : vₜ.length = n)
    (hd : blockIsDyn lₜ.block ↔ blockIsDyn lₛ.block)
    (hp : ∀ o, (∀ s, (lₜ.block, s) ∉ L) → (∀ t, (t, lₛ.block) ∉ L) →
      P (lₜ +ₗ o) (lₛ +ₗ o) (some 1)) :
    ⊢ heapbijInterp L P -∗ lₜ ↦t∗ vₜ -∗ lₛ ↦s∗ vₛ -∗
      ([∗list] _i ↦ t;s ∈ vₜ;vₛ, vrel t s) -∗
      targetBlockSize lₜ (some n) -∗ sourceBlockSize lₛ (some n) ==∗
      heapbijInterp ({(lₜ.block, lₛ.block)} ∪ L) P ∗ lₜ ↔h lₛ := by
  unfold heapbijInterp
  iintro ⟨Hauth, Hheap⟩ Ht Hs Hrel Haₜ Haₛ
  ihave %hₜ := heapBlockSize_idx gs.sheapG_heapTarget $$ Haₜ
  ihave %hₛ := heapBlockSize_idx gs.sheapG_heapSource $$ Haₛ
  ihave %hextₜ : ⌜¬ ∃ p ∈ L, lₜ.block = p.1⌝ $$ [Hheap Haₜ]
  · iintro %h
    obtain ⟨⟨t, s⟩, hm, he⟩ := h
    icases bigSepS_elem_of hm $$ Hheap with Hr
    unfold allocRel
    icases Hr with ⟨%n', %_, %_, -, -, -, Haₜ', -⟩
    iapply heapBlockSize_excl gs.sheapG_heapTarget lₜ ⟨t, 0⟩ _ n' he $$ Haₜ Haₜ'
  ihave %hextₛ : ⌜¬ ∃ p ∈ L, lₛ.block = p.2⌝ $$ [Hheap Haₛ]
  · iintro %h
    obtain ⟨⟨t, s⟩, hm, he⟩ := h
    icases bigSepS_elem_of hm $$ Hheap with Hr
    unfold allocRel
    icases Hr with ⟨%n', %_, %_, -, -, -, -, Haₛ'⟩
    iapply heapBlockSize_excl gs.sheapG_heapSource lₛ ⟨s, 0⟩ _ n' he $$ Haₛ Haₛ'
  have hft : ∀ s, (lₜ.block, s) ∉ L := fun s h => hextₜ ⟨_, h, rfl⟩
  have hfs : ∀ t, (t, lₛ.block) ∉ L := fun t h => hextₛ ⟨_, h, rfl⟩
  have extend : ⊢ heapbijAuth L ==∗
      heapbijAuth ({(lₜ.block, lₛ.block)} ∪ L) ∗ blockRel lₜ.block lₛ.block :=
    set_bij_own_extend lₜ.block lₛ.block hft hfs
  imod extend $$ Hauth with ⟨Hauth, #Helem⟩
  imodintro
  isplitr []
  · iframe Hauth
    rw [← LawfulSet.insert_union]
    iapply (bigSepS_insert (hft lₛ.block)).mpr
    iframe Hheap
    unfold allocRel
    iexists (some n), vₜ, vₛ
    obtain ⟨bₜ, oₜ⟩ := lₜ
    obtain ⟨bₛ, oₛ⟩ := lₛ
    change oₜ = 0 at hₜ
    change oₛ = 0 at hₛ
    subst oₜ oₛ
    iframe Haₜ Haₛ
    isplitr
    · ipureintro
      exact ht
    isplitr
    · ipureintro
      exact hd
    unfold targetPointstoVec sourcePointstoVec heapPointstoVec
    ihave Hvs := bigSepL2_sepL_2 $$ [Ht] Hs
    · isplit
      · ipureintro
        exact ht.trans hs.symm
      · iexact Ht
    ihave Hboth := bigSepL2_sep_eqv.mpr $$ [$Hrel $Hvs]
    iapply bigSepL2_impl $$ Hboth
    iintro !> %i %t %s %_ %_ ⟨Hv, Ht, Hs⟩
    iexists (LockState.read 0), (some (1 : Qp))
    dsimp only
    simp only [mk_locAdd]
    iframe Hv Ht Hs
    ipureintro
    simpa only [mk_locAdd] using hp i hft hfs
  · unfold locRel
    iframe Helem
    ipureintro
    exact hₜ.trans hₛ.symm

@[rocq_alias simuliris.simulang.heapbij.heapbij_insert_globals]
theorem heapbij_insert_globals (P : Loc → Loc → Option Qp → Prop)
    (L : GSet (Block × Block)) (globals : GMap Ident Val)
    (hp : ∀ n o, P (globalLoc n +ₗ o) (globalLoc n +ₗ o) (some 1)) :
    ⊢ heapbijInterp L P -∗
      ([∗map] g ↦ v ∈ globals,
        globalLoc g ↦t v ∗ targetBlockSize (globalLoc g) (some 1) ∗
        globalLoc g ↦s v ∗ sourceBlockSize (globalLoc g) (some 1)) -∗
      ([∗map] _g ↦ v ∈ globals, vrel v v) ==∗
      ∃ L', heapbijInterp L' P ∗ ([∗set] g ∈ dom globals, globalLoc g ↔h globalLoc g) := by
  iintro Hbij Hmt Hvs
  iinduction globals using GMap.inductionOn with
  | empty =>
    iexists L
    imodintro
    iframe Hbij
    rw [dom_empty]
    iapply bigSepS_empty.mpr
    itrivial
  | insert g v globals hg ih =>
    have hg' : get? globals g = none := hg
    rw [dom_insert, ← partialMap_insert, (bigSepM_insert hg').to_eq, (bigSepM_insert hg').to_eq]
    icases Hmt with ⟨⟨Ht, Hat, Hs, Has⟩, Hmt⟩
    icases Hvs with ⟨Hv, Hvs⟩
    imod ih $$ Hbij Hmt Hvs with ⟨%L', Hbij, Hgs⟩
    ihave Ht := (heapPointstoVec_singleton gs.sheapG_heapTarget (globalLoc g) 1 v).mpr $$ Ht
    ihave Hs := (heapPointstoVec_singleton gs.sheapG_heapSource (globalLoc g) 1 v).mpr $$ Hs
    imod heapbij_insertN L' (globalLoc g) (globalLoc g) [v] [v] 1 P (by decide) rfl rfl
      .rfl (fun o _ _ => hp g o) $$ Hbij Ht Hs [Hv] Hat Has with ⟨Hbij, Hl⟩
    · iapply bigSepL2_cons.mpr
      iframe Hv
      iapply bigSepL2_nil.mpr
      itrivial
    imodintro
    iexists ({((globalLoc g).block, (globalLoc g).block)} ∪ L')
    iframe Hbij
    have hn : g ∉ dom globals := by simp [hg]
    rw [← LawfulSet.insert_union]
    iapply (bigSepS_insert hn).mpr
    iframe Hl Hgs

@[rocq_alias simuliris.simulang.heapbij.heapbij_block_size_ne]
theorem heapbij_blockSize_ne (l₁ t₂ s₂ : Loc) (n : Option Nat) (L : GSet (Block × Block))
    (P : Loc → Loc → Option Qp → Prop) :
    ⊢ t₂ ↔h s₂ -∗ sourceBlockSize l₁ n -∗ heapbijInterp L P -∗ ⌜l₁.block ≠ s₂.block⌝ := by
  unfold locRel
  iintro ⟨Hbij, -⟩ Hf Hint
  icases heapbij_access L P t₂.block s₂.block $$ Hint Hbij with ⟨%_, Halloc, -⟩
  unfold allocRel
  icases Halloc with ⟨%n', %_, %_, -, -, -, -, Haₛ⟩
  by_cases he : l₁.block = s₂.block
  · icases heapBlockSize_excl gs.sheapG_heapSource l₁ ⟨s₂.block, 0⟩ n n' he $$ Hf Haₛ with %h
    exact h.elim
  · ipureintro
    exact he

end Laws
end Simuliris.SimuLang
