/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/tkmap_view.v at 669e5f6.
-/
module

public import Iris.Algebra.View
public import Iris.Algebra.Heap
public import Iris.Algebra.Frac
public import Iris.Algebra.DFrac
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.Algebra.IsOp
public import Iris.Algebra.BigOp
public import Iris.Instances.Lib.GhostMap
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Simuliris.TreeBorrows.Defs
public import Simuliris.Iris.SubG
public import Simuliris.Std.Seal

/-! Tag-kind maps. Upstream adapts the view construction of the Iris
development at https://gitlab.mpi-sws.org/iris/iris.

The big-operator and discrete ownership proofs follow Iris-Lean's
Algebra/HeapView.lean and Instances/Lib/GhostMap.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Released under Apache 2.0
as described in third_party/iris-lean/LICENSE. -/

@[expose] public section

namespace Simuliris.TreeBorrows
open Iris Iris.OFE Iris.ORA Iris.Std Iris.COFE Stdpp

local stepindex Nat

section TagKind

@[rocq_alias simuliris.tree_borrows.tkmap_view.tagKindR]
abbrev TagKindR := Csum (Excl Unit) (Csum (Csum (Excl Unit) (Excl Unit)) Unit)

section
variable {SI : Type _} [SIdx SI]
local stepindex SI

@[rocq_alias simuliris.tree_borrows.tkmap_view.tag_kindO]
instance tagKindO : OFE TagKind := OFE.ofDiscrete _
instance : OFE.Discrete TagKind := ⟨fun h => h⟩

end

@[rocq_alias simuliris.tree_borrows.tkmap_view.tagKindR_discrete]
instance tagKindR_discrete : ORA.Discrete TagKindR := inferInstance

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_unq]
def toTgkRUnq : TkActivationKind → Csum (Excl Unit) (Excl Unit)
  | .res => .inl (.excl ())
  | .act => .inr (.excl ())

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR]
def toTgkR : TagKind → TagKindR
  | .local_ => .inl (.excl ())
  | .unq variant => .inr (.inl (toTgkRUnq variant))
  | .pub => .inr (.inr ())

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_valid]
theorem toTgkR_valid (tk : TagKind) : ✓ (toTgkR tk) := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> trivial

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_validN]
theorem toTgkR_validN (tk : TagKind) (n : Nat) : ✓{n} (toTgkR tk) := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> trivial

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_inj]
theorem toTgkR_inj (n : Nat) {tk tk' : TagKind} (h : toTgkR tk ≡{n}≡ toTgkR tk') :
    tk = tk' := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> rcases tk' with _ | (⟨⟩ | ⟨⟩) | _ <;>
    first | rfl | contradiction

@[rocq_alias simuliris.tree_borrows.tkmap_view.tgkR_validN_inv]
theorem tgkR_validN_inv (tkr : TagKindR) (n : Nat) (hv : ✓{n} tkr) :
    ∃ tk, tkr = toTgkR tk := by
  rw [← valid_iff_validN'] at hv
  rcases tkr with (⟨⟨⟩⟩ | _) | (((⟨⟨⟩⟩ | _) | (⟨⟨⟩⟩ | _) | _) | ⟨⟩ | _) | _
  · exact ⟨.local_, rfl⟩
  · contradiction
  · exact ⟨.unq .res, rfl⟩
  · contradiction
  · exact ⟨.unq .act, rfl⟩
  · contradiction
  · contradiction
  · exact ⟨.pub, rfl⟩
  · contradiction
  · contradiction

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_unq_res_excl]
instance toTgkR_unq_res_excl : Exclusive (toTgkR (.unq .res)) := by
  simp only [toTgkR, toTgkRUnq]
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_unq_act_excl]
instance toTgkR_unq_act_excl : Exclusive (toTgkR (.unq .act)) := by
  simp only [toTgkR, toTgkRUnq]
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_local_excl]
instance toTgkR_local_excl : Exclusive (toTgkR .local_) := by unfold toTgkR; infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_not_pub_excl]
theorem toTgkR_not_pub_excl (tk : TagKind) (h : tk ≠ .pub) : Exclusive (toTgkR tk) := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> first | contradiction | infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_op_validN]
theorem toTgkR_op_validN (n : Nat) (tk tk' : TagKind) (h : ✓{n} (toTgkR tk • toTgkR tk')) :
    tk = .pub ∧ tk' = .pub := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> rcases tk' with _ | (⟨⟩ | ⟨⟩) | _ <;>
    first | exact ⟨rfl, rfl⟩ | contradiction

@[rocq_alias simuliris.tree_borrows.tkmap_view.to_tgkR_op_valid]
theorem toTgkR_op_valid (tk tk' : TagKind) (h : ✓ (toTgkR tk • toTgkR tk')) :
    tk = .pub ∧ tk' = .pub := by
  rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> rcases tk' with _ | (⟨⟩ | ⟨⟩) | _ <;>
    first | exact ⟨rfl, rfl⟩ | contradiction

@[rocq_alias simuliris.tree_borrows.tkmap_view.tagKindR_incl_eq]
theorem tagKindR_incl_eq (k₁ k₂ : TagKindR) (hv : ✓ k₂) (incl : k₁ ≼ k₂) : k₁ = k₂ := by
  rcases Csum.included.mp incl with rfl | ⟨x, y, rfl, rfl, hi⟩ | ⟨x, y, rfl, rfl, hi⟩
  · contradiction
  · exact absurd (Csum.inl_valid.mp hv) (not_valid_of_excl_inc hi)
  · rcases Csum.included.mp hi with rfl | ⟨a, b, rfl, rfl, hi'⟩ | ⟨⟨⟩, ⟨⟩, rfl, rfl, _⟩
    · contradiction
    · have hv' := Csum.inl_valid.mp (Csum.inr_valid.mp hv)
      rcases Csum.included.mp hi' with rfl | ⟨u, v, rfl, rfl, hi''⟩ | ⟨u, v, rfl, rfl, hi''⟩
      · contradiction
      · exact absurd (Csum.inl_valid.mp hv') (not_valid_of_excl_inc hi'')
      · exact absurd (Csum.inr_valid.mp hv') (not_valid_of_excl_inc hi'')
    · rfl

end TagKind

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_fragUR]
protected abbrev tkmapViewFragUR (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V] : UORA (GMap K (TagKindR × Agree V)) :=
  inferInstance

attribute [local instance] TreeBorrows.tkmapViewFragUR

section Rel

variable {K : Type _} [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
  {V : Type _} [OFE V]

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_raw]
protected def tkmapViewRelRaw (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V]
    (n : Nat) (m : GMap K (TagKind × V)) (f : GMap K (TagKindR × Agree V)) : Prop :=
  GMap.Forall (fun k dv => ∃ v tk, dv.2 ≡{n}≡ toAgree v ∧ dv.1 ≡{n}≡ toTgkR tk ∧
    m[k]? = some (tk, v)) f

open Simuliris.TreeBorrows (tkmapViewRelRaw)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_raw_mono]
protected theorem tkmapViewRelRaw_mono (n₁ n₂ : Nat) (m₁ m₂ : GMap K (TagKind × V))
    (f₁ f₂ : GMap K (TagKindR × Agree V)) (hr : tkmapViewRelRaw K V n₁ m₁ f₁)
    (hm : m₁ ≡{n₂}≡ m₂) (hf : f₂ ≼{n₂} f₁) (hn : n₂ ≤ n₁) :
    tkmapViewRelRaw K V n₂ m₂ f₂ := by
  rintro k ⟨tk, va⟩ hk
  have hlookup : f₂[k]? ≼{n₂} f₁[k]? :=
    (Heap.lookup_incN (m1 := f₂) (m2 := f₁) (n := n₂)).mp hf k
  rw [hk] at hlookup
  rcases Option.incN_iff.mp hlookup with h | ⟨a, ⟨tk', va'⟩, he, hf₁, hi⟩
  · contradiction
  cases he
  obtain ⟨v, tk₀, hag, htk, hm₁⟩ := hr k _ hf₁
  obtain ⟨⟨tk'', v'⟩, hm₂, hd⟩ := dist_some_inv_l (hm k) hm₁
  obtain ⟨htk₀, hv⟩ := hd
  change tk₀ = tk'' at htk₀
  subst tk''
  refine ⟨v', tk₀, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, hm₂⟩
  have hv' := (hag.le hn).trans (NonExpansive.ne (f := toAgree) hv)
  rcases hi with heq | hin
  · obtain ⟨heqt, heqv⟩ := heq
    refine ⟨heqv.trans hv', ?_⟩
    rw [show tk = tk' from (OFE.Discrete.discrete_iff n₂).mpr heqt]
    exact htk.le hn
  · obtain ⟨hit, hiv⟩ := (Prod.mk_incN_mk ..).mp hin
    constructor
    · refine Dist.trans (Agree.valid_includedN ?_ hiv) hv'
      exact validN_of_le hn (validN_ne hag.symm Agree.toAgree_validN)
    · refine Dist.trans ?_ (htk.le hn)
      apply (OFE.Discrete.discrete_iff n₂).mp
      apply tagKindR_incl_eq _ _ _ ((inc_iff_incN _).mpr hit)
      change tk' ≡{n₁}≡ toTgkR tk₀ at htk
      rw [discrete htk]
      exact toTgkR_valid _

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_raw_valid]
protected theorem tkmapViewRelRaw_valid (n : Nat) (m : GMap K (TagKind × V))
    (f : GMap K (TagKindR × Agree V)) (hr : tkmapViewRelRaw K V n m f) : ✓{n} f := by
  intro k
  change ✓{n} f[k]?
  cases hk : f[k]? with
  | none => trivial
  | some dv =>
    obtain ⟨v, tk, hag, htk, _⟩ := hr k dv hk
    refine ⟨validN_ne htk.symm ?_, validN_ne hag.symm Agree.toAgree_validN⟩
    rw [← valid_iff_validN']
    rcases tk with _ | (⟨⟩ | ⟨⟩) | _ <;> trivial

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_raw_unit]
protected theorem tkmapViewRelRaw_unit (n : Nat) :
    ∃ m, tkmapViewRelRaw K V n m UORA.unit := by
  refine ⟨∅, fun k dv hk => ?_⟩
  change (∅ : GMap K (TagKindR × Agree V))[k]? = some dv at hk
  simp at hk

open Simuliris.TreeBorrows (tkmapViewRelRaw_mono tkmapViewRelRaw_valid tkmapViewRelRaw_unit)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel]
protected local instance tkmapViewRel : IsViewRel (tkmapViewRelRaw K V) :=
  IsViewRel.ofMonoInc (tkmapViewRelRaw_mono _ _ _ _ _ _) tkmapViewRelRaw_valid tkmapViewRelRaw_unit

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_exists]
protected theorem tkmapViewRel_exists (n : Nat) (f : GMap K (TagKindR × Agree V)) :
    (∃ m, tkmapViewRelRaw K V n m f) ↔ ✓{n} f := by
  refine ⟨fun ⟨m, h⟩ => tkmapViewRelRaw_valid n m f h, fun hf => ?_⟩
  suffices ∃ m, tkmapViewRelRaw K V n m f ∧ ∀ k : K, f[k]? = none → m[k]? = none by
    obtain ⟨m, hm, _⟩ := this
    exact ⟨m, hm⟩
  classical
  induction f using GMap.inductionOn with
  | empty =>
    refine ⟨∅, fun k dv hk => ?_, fun _ _ => by simp⟩
    simp at hk
  | insert k dv f hk ih =>
    rcases dv with ⟨tk, ag⟩
    have ha : ✓{n} (f.insert k (tk, ag))[k]? := hf k
    rw [Std.ExtTreeMap.getElem?_insert_self] at ha
    obtain ⟨ht, hv⟩ := ha
    obtain ⟨v, he⟩ := Agree.toAgree_uninjN hv
    obtain ⟨m, hm, hdom⟩ := ih (by
      intro j
      change ✓{n} f[j]?
      by_cases hj : j = k
      · rw [hj, hk]; trivial
      · rw [← GMap.lookup_insert_ne (m := f) (v := (tk, ag)) hj]
        exact hf j)
    obtain ⟨tk', ht'⟩ := tgkR_validN_inv tk n ht
    refine ⟨m.insert k (tk', v), ?_, ?_⟩
    · intro j dv h
      by_cases hj : j = k
      · subst j
        rw [Std.ExtTreeMap.getElem?_insert_self] at h
        cases h
        exact ⟨v, tk', he.symm, ht'.dist, Std.ExtTreeMap.getElem?_insert_self⟩
      · rw [GMap.lookup_insert_ne hj] at h
        obtain ⟨v', t, hag, htk, hlook⟩ := hm j dv h
        exact ⟨v', t, hag, htk, (GMap.lookup_insert_ne hj).trans hlook⟩
    · intro j h
      by_cases hj : j = k
      · rw [hj, Std.ExtTreeMap.getElem?_insert_self] at h
        contradiction
      · rw [GMap.lookup_insert_ne hj] at h ⊢
        exact hdom j h

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_unit]
protected theorem tkmapViewRel_unit (n : Nat) (m : GMap K (TagKind × V)) :
    tkmapViewRelRaw K V n m UORA.unit := by
  intro k dv hk
  change (∅ : GMap K (TagKindR × Agree V))[k]? = some dv at hk
  simp at hk

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_discrete]
protected theorem tkmapViewRel_discrete [OFE.Discrete V] : IsViewRelDiscrete (tkmapViewRelRaw K V) where
  discrete _ _ _ hr k dv hk := by
    obtain ⟨v, tk, hag, ht, hm⟩ := hr k dv hk
    exact ⟨v, tk, (discrete hag).dist, (discrete ht).dist, hm⟩

end Rel

open Simuliris.TreeBorrows (tkmapViewRelRaw tkmapViewRel_unit tkmapViewRel_exists tkmapViewRel_discrete)
attribute [local instance] TreeBorrows.tkmapViewRel tkmapViewRel_discrete

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view]
abbrev TkmapView (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V] :=
  View (tkmapViewRelRaw K V)

section ViewTypes

variable {K : Type _} [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
  {V : Type _} [OFE V]

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_viewO]
abbrev tkmapViewO (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V] :
    OFE (TkmapView K V) := inferInstance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_viewR]
abbrev tkmapViewR (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V] :
    ORA (TkmapView K V) := inferInstance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_viewUR]
abbrev tkmapViewUR (K : Type _) [DecidableEq K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (V : Type _) [OFE V] :
    UORA (TkmapView K V) := inferInstance

attribute [instance] tkmapViewR tkmapViewUR

open View One PartialMap LawfulPartialMap

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth]
def tkmapViewAuth (q : Qp) (m : GMap K (TagKind × V)) : TkmapView K V := ●V{.own q} m

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag]
def tkmapViewFrag (k : K) (tk : TagKind) (v : V) : TkmapView K V :=
  ◯V (PartialMap.singleton k (toTgkR tk, toAgree v))

section Lemmas

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_ne]
instance tkmapViewAuth_ne (q : Qp) : NonExpansive (tkmapViewAuth (K := K) (V := V) q) :=
  View.auth_ne

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_proper]
theorem tkmapViewAuth_proper (q : Qp) {m₁ m₂ : GMap K (TagKind × V)} (h : m₁ = m₂) :
    tkmapViewAuth q m₁ = tkmapViewAuth q m₂ :=
  OFE.eq_dist.mpr fun n => (tkmapViewAuth_ne q).ne (n := n) h.dist

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_ne]
instance tkmapViewFrag_ne (k : K) (tk : TagKind) : NonExpansive (tkmapViewFrag (V := V) k tk) where
  ne n v v' hv := by
    refine View.frag_ne.ne (fun j => ?_)
    by_cases h : k = j
    · rw [get?_singleton_eq h, get?_singleton_eq h]
      exact some_dist_some.mpr ⟨.rfl, toAgree.ne.ne hv⟩
    · rw [get?_singleton_ne h, get?_singleton_ne h]

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_proper]
theorem tkmapViewFrag_proper (k : K) (tk : TagKind) {v₁ v₂ : V} (h : v₁ = v₂) :
    tkmapViewFrag k tk v₁ = tkmapViewFrag k tk v₂ :=
  OFE.eq_dist.mpr fun n => (tkmapViewFrag_ne k tk).ne (n := n) h.dist

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_rel_lookup]
protected theorem tkmapViewRel_lookup (n : Nat) (m : GMap K (TagKind × V))
    (k : K) (tk : TagKind) (v : V) :
    tkmapViewRelRaw K V n m (PartialMap.singleton k (toTgkR tk, toAgree v)) ↔
      m[k]? ≡{n}≡ some (tk, v) := by
  constructor
  · intro hr
    obtain ⟨v', tk', hag, ht, hm⟩ := hr k (toTgkR tk, toAgree v) (by
      change get? (PartialMap.singleton k _ : GMap K (TagKindR × Agree V)) k = _
      rw [get?_singleton_eq rfl])
    rw [hm, toTgkR_inj n ht]
    exact some_dist_some.mpr ⟨rfl, (toAgree.inj hag).symm⟩
  · intro h j dv hj
    obtain ⟨⟨tk', v'⟩, hm, hd⟩ := dist_some h
    change get? (PartialMap.singleton k (toTgkR tk, toAgree v) : GMap K _) j = some dv at hj
    by_cases he : k = j
    · subst j
      rw [get?_singleton_eq rfl] at hj
      cases hj
      exact ⟨v', tk', toAgree.ne.ne hd.2, (congrArg toTgkR (show tk = tk' from hd.1)).dist, hm⟩
    · rw [get?_singleton_ne he] at hj
      contradiction

open Simuliris.TreeBorrows (tkmapViewRel_lookup)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op]
theorem tkmapViewAuth_frac_op (p q : Qp) (m : GMap K (TagKind × V)) :
    tkmapViewAuth (p + q) m = tkmapViewAuth p m • tkmapViewAuth q m := by
  unfold tkmapViewAuth
  rw [← DFrac.op_own, View.auth_op_auth_eqv]

-- IsOp changes the output parameters with the direction, as in Iris.HeapView.
set_option synthInstance.checkSynthOrder false in
@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_is_op]
instance tkmapViewAuth_frac_isOp {d : IsOp.Direction} (q q₁ q₂ : Qp)
    (m : GMap K (TagKind × V)) [h : IsOp d q q₁ q₂] :
    IsOp d (tkmapViewAuth q m) (tkmapViewAuth q₁ m) (tkmapViewAuth q₂ m) := by
  unfold tkmapViewAuth
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_invN]
theorem tkmapViewAuth_frac_op_invN (n : Nat) (p : Qp) (m₁ : GMap K (TagKind × V))
    (q : Qp) (m₂ : GMap K (TagKind × V)) :
    ✓{n} (tkmapViewAuth p m₁ • tkmapViewAuth q m₂) → m₁ ≡{n}≡ m₂ :=
  View.dist_of_validN_auth

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_inv]
theorem tkmapViewAuth_frac_op_inv (p : Qp) (m₁ : GMap K (TagKind × V))
    (q : Qp) (m₂ : GMap K (TagKind × V)) :
    ✓ (tkmapViewAuth p m₁ • tkmapViewAuth q m₂) → m₁ = m₂ :=
  View.eq_of_valid_auth

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_inv_L]
theorem tkmapViewAuth_frac_op_inv_L (q : Qp) (m₁ : GMap K (TagKind × V))
    (p : Qp) (m₂ : GMap K (TagKind × V)) :
    ✓ (tkmapViewAuth p m₁ • tkmapViewAuth q m₂) → m₁ = m₂ :=
  View.eq_of_valid_auth

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_valid]
theorem tkmapViewAuth_frac_valid (m : GMap K (TagKind × V)) (q : Qp) :
    ✓ (tkmapViewAuth q m) ↔ q.val ≤ 1 :=
  View.auth_valid_iff.trans (and_iff_left_of_imp fun _ n => tkmapViewRel_unit n m)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_valid]
theorem tkmapViewAuth_valid (m : GMap K (TagKind × V)) : ✓ (tkmapViewAuth 1 m) :=
  (tkmapViewAuth_frac_valid m _).mpr DFrac.valid_own_one

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_validN]
theorem tkmapViewAuth_frac_op_validN (n : Nat) (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    ✓{n} (tkmapViewAuth q₁ m₁ • tkmapViewAuth q₂ m₂) ↔ ✓ (q₁ + q₂) ∧ m₁ ≡{n}≡ m₂ :=
  View.auth_op_auth_validN_iff.trans <|
    and_congr_right fun _ => and_iff_left_of_imp fun _ => tkmapViewRel_unit n m₁

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_valid]
theorem tkmapViewAuth_frac_op_valid (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    ✓ (tkmapViewAuth q₁ m₁ • tkmapViewAuth q₂ m₂) ↔ (q₁ + q₂).val ≤ 1 ∧ m₁ = m₂ :=
  View.auth_op_auth_valid_iff.trans <|
    and_congr_right fun _ => and_iff_left_of_imp fun _ n => tkmapViewRel_unit n m₁

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_frac_op_valid_L]
theorem tkmapViewAuth_frac_op_valid_L (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    ✓ (tkmapViewAuth q₁ m₁ • tkmapViewAuth q₂ m₂) ↔ ✓ (q₁ + q₂) ∧ m₁ = m₂ :=
  tkmapViewAuth_frac_op_valid _ _ _ _

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_op_validN]
theorem tkmapViewAuth_op_validN (n : Nat) (m₁ m₂ : GMap K (TagKind × V)) :
    ✓{n} (tkmapViewAuth 1 m₁ • tkmapViewAuth 1 m₂) ↔ False :=
  View.auth_one_op_auth_one_validN_iff

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_auth_op_valid]
theorem tkmapViewAuth_op_valid (m₁ m₂ : GMap K (TagKind × V)) :
    ✓ (tkmapViewAuth 1 m₁ • tkmapViewAuth 1 m₂) ↔ False :=
  View.auth_one_op_auth_one_valid_iff

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_validN]
theorem tkmapViewFrag_validN (n : Nat) (k : K) (tk : TagKind) (v : V) :
    ✓{n} (tkmapViewFrag k tk v) := by
  rw [tkmapViewFrag, View.frag_validN_iff, tkmapViewRel_exists,
    Heap.singleton_validN_iff, Prod.mk_validN]
  exact ⟨toTgkR_validN tk n, Agree.toAgree_validN⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_valid]
theorem tkmapViewFrag_valid (k : K) (tk : TagKind) (v : V) :
    ✓ (tkmapViewFrag k tk v) :=
  valid_validN.mpr fun n => tkmapViewFrag_validN n k tk v

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_op_validN]
theorem tkmapViewFrag_op_validN (n : Nat) (k : K) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    ✓{n} (tkmapViewFrag k tk₁ v₁ • tkmapViewFrag k tk₂ v₂) ↔
      ✓ (toTgkR tk₁ • toTgkR tk₂) ∧ v₁ ≡{n}≡ v₂ := by
  rw [tkmapViewFrag, tkmapViewFrag, ← View.frag_op_eq, View.frag_validN_iff,
    tkmapViewRel_exists, Heap.singleton_op_singleton, Heap.singleton_validN_iff,
    Prod.mk_op_mk, Prod.mk_validN]
  exact and_congr (valid_iff_validN' n).symm Agree.toAgree_op_validN_iff_dist

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_op_valid]
theorem tkmapViewFrag_op_valid (k : K) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    ✓ (tkmapViewFrag k tk₁ v₁ • tkmapViewFrag k tk₂ v₂) ↔
      ✓ (toTgkR tk₁ • toTgkR tk₂) ∧ v₁ = v₂ := by
  rw [tkmapViewFrag, tkmapViewFrag, ← View.frag_op_eq, View.frag_valid_iff]
  simp only [tkmapViewRel_exists, ← valid_validN, Heap.singleton_op_singleton,
    Heap.singleton_valid_iff, Prod.mk_op_mk, Prod.mk_valid, toAgree_op_valid_iff_eq]

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_op_valid_L]
theorem tkmapViewFrag_op_valid_L (k : K) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    ✓ (tkmapViewFrag k tk₁ v₁ • tkmapViewFrag k tk₂ v₂) ↔
      ✓ (toTgkR tk₁ • toTgkR tk₂) ∧ v₁ = v₂ :=
  tkmapViewFrag_op_valid _ _ _ _ _

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_frac_validN]
theorem tkmapView_both_frac_validN (n : Nat) (q : Qp) (m : GMap K (TagKind × V))
    (k : K) (tk : TagKind) (v : V) :
    ✓{n} (tkmapViewAuth q m • tkmapViewFrag k tk v) ↔ q.val ≤ 1 ∧ m[k]? ≡{n}≡ some (tk, v) := by
  rw [tkmapViewAuth, tkmapViewFrag, View.auth_op_frag_validN_iff, tkmapViewRel_lookup]
  exact Iff.rfl

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_validN]
theorem tkmapView_both_validN (n : Nat) (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V) :
    ✓{n} (tkmapViewAuth 1 m • tkmapViewFrag k tk v) ↔ m[k]? ≡{n}≡ some (tk, v) := by
  rw [tkmapView_both_frac_validN]
  exact and_iff_right DFrac.valid_own_one

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_frac_valid]
theorem tkmapView_both_frac_valid (q : Qp) (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V) :
    ✓ (tkmapViewAuth q m • tkmapViewFrag k tk v) ↔ q.val ≤ 1 ∧ m[k]? = some (tk, v) := by
  rw [tkmapViewAuth, tkmapViewFrag, View.auth_op_frag_valid_iff]
  exact and_congr DFrac.valid_own ((forall_congr' fun n => tkmapViewRel_lookup n m k tk v).trans
    eq_dist.symm)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_frac_valid_L]
theorem tkmapView_both_frac_valid_L (q : Qp) (m : GMap K (TagKind × V))
    (k : K) (tk : TagKind) (v : V) :
    ✓ (tkmapViewAuth q m • tkmapViewFrag k tk v) ↔ ✓ q ∧ m[k]? = some (tk, v) :=
  tkmapView_both_frac_valid _ _ _ _ _

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_valid]
theorem tkmapView_both_valid (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V) :
    ✓ (tkmapViewAuth 1 m • tkmapViewFrag k tk v) ↔ m[k]? = some (tk, v) := by
  rw [tkmapView_both_frac_valid]
  exact and_iff_right DFrac.valid_own_one

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_both_valid_L]
theorem tkmapView_both_valid_L (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V) :
    ✓ (tkmapViewAuth 1 m • tkmapViewFrag k tk v) ↔ m[k]? = some (tk, v) :=
  tkmapView_both_valid _ _ _ _

open Algebra GMap

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_alloc]
theorem tkmapView_alloc (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V)
    (hf : m[k]? = none) :
    tkmapViewAuth 1 m ~~> tkmapViewAuth 1 (m.insert k (tk, v)) • tkmapViewFrag k tk v := by
  apply View.auth_one_alloc
  intro n bf hr j dv hj
  change get? (M := GMap K) _ j = some dv at hj
  rw [Heap.get?_op] at hj
  by_cases h : j = k
  · subst j
    have hb : get? bf k = none := by
      cases he : get? bf k with
      | none => rfl
      | some w =>
        obtain ⟨_, _, _, _, hm⟩ := hr k w he
        rw [hf] at hm
        contradiction
    rw [get?_singleton_eq rfl, hb] at hj
    change some _ = some dv at hj
    cases hj
    exact ⟨v, tk, .rfl, .rfl, Std.ExtTreeMap.getElem?_insert_self⟩
  · rw [get?_singleton_ne (Ne.symm h)] at hj
    obtain ⟨v', tk', ha, ht, hm⟩ := hr j dv hj
    exact ⟨v', tk', ha, ht, (lookup_insert_ne h).trans hm⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_alloc_big]
theorem tkmapView_alloc_big (m m' : GMap K (TagKind × V))
    (hd : PartialMap.disjoint m' m) :
    tkmapViewAuth 1 m ~~> tkmapViewAuth 1 (m' ∪ₘ m) •
      ([^ op map] k ↦ va ∈ m', tkmapViewFrag k va.1 va.2) := by
  induction m' using GMap.inductionOn with
  | empty =>
    rw [BigOpM.bigOpM_empty, GMap.union_empty_left, unit_right_id]
  | insert k dv m' hk ih =>
    rcases dv with ⟨tk, v⟩
    have hd' : PartialMap.disjoint m' m := by
      apply (disjoint_spec _ _).mpr
      intro j x y hj hy
      by_cases h : j = k
      · rw [h, hk] at hj
        contradiction
      exact (disjoint_spec _ _).mp hd j x y ((lookup_insert_ne h).trans hj) hy
    have hm : m[k]? = none := by
      cases h : m[k]? with
      | none => rfl
      | some w =>
        exact False.elim ((disjoint_spec _ _).mp hd k _ w Std.ExtTreeMap.getElem?_insert_self h)
    refine (ih hd').trans ?_
    rw [insert_union, ← partialMap_insert m' k, BigOpM.bigOpM_insert_eq _ _ hk, assoc']
    exact Update.op (tkmapView_alloc _ _ _ _ (by rw [lookup_union, hk, hm]; rfl)) .id

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_delete]
theorem tkmapView_delete (m : GMap K (TagKind × V)) (k : K) (v : V) (tk : TagKind)
    (ht : tk ≠ .pub) :
    tkmapViewAuth 1 m • tkmapViewFrag k tk v ~~> tkmapViewAuth 1 (m.erase k) := by
  apply View.auth_one_op_frag_dealloc
  intro n bf hr j dv hj
  by_cases h : j = k
  · subst j
    obtain ⟨_, tk', _, he, _⟩ := hr k ((toTgkR tk, toAgree v) • dv) (by
      change get? (M := GMap K) _ k = some _
      rw [Heap.get?_op, get?_singleton_eq rfl, show get? bf k = some dv from hj]
      rfl)
    haveI := toTgkR_not_pub_excl tk ht
    change toTgkR tk • dv.1 ≡{n}≡ toTgkR tk' at he
    exfalso
    apply not_valid_exclN_op_left (n := n) (x := toTgkR tk) (y := dv.1)
    rw [← valid_iff_validN', discrete he]
    exact toTgkR_valid tk'
  · obtain ⟨v', tk', ha, he, hm⟩ := hr j dv (by
      change get? (M := GMap K) _ j = some dv
      rw [Heap.get?_op, get?_singleton_ne (Ne.symm h)]
      exact hj)
    exact ⟨v', tk', ha, he, (lookup_erase_ne h).trans hm⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_update]
theorem tkmapView_update (m : GMap K (TagKind × V)) (k : K) (tk tk' : TagKind) (v v' : V)
    (ht : tk ≠ .pub) :
    tkmapViewAuth 1 m • tkmapViewFrag k tk v ~~>
      tkmapViewAuth 1 (m.insert k (tk', v')) • tkmapViewFrag k tk' v' := by
  apply View.auth_one_op_frag_update
  intro n bf hr j dv hj
  change get? (M := GMap K) _ j = some dv at hj
  rw [Heap.get?_op] at hj
  by_cases h : j = k
  · subst j
    have hb : get? bf k = none := by
      have hv : ✓{n} get? (PartialMap.singleton k (toTgkR tk, toAgree v) • bf) k :=
        IsViewRel.rel_validN n m _ hr k
      rw [Heap.get?_op, get?_singleton_eq rfl] at hv
      cases he : get? bf k with
      | none => rfl
      | some w =>
        rw [he] at hv
        change ✓{n} ((toTgkR tk, toAgree v) • w) at hv
        rcases w with ⟨tkr, va⟩
        rw [Prod.mk_op_mk] at hv
        haveI := toTgkR_not_pub_excl tk ht
        exact False.elim (not_valid_exclN_op_left (n := n) (x := toTgkR tk) (y := tkr) hv.1)
    rw [get?_singleton_eq rfl, hb] at hj
    change some _ = some dv at hj
    cases hj
    exact ⟨v', tk', .rfl, .rfl, Std.ExtTreeMap.getElem?_insert_self⟩
  · rw [get?_singleton_ne (Ne.symm h)] at hj
    obtain ⟨v'', tk', ha, he, hm⟩ := hr j dv (by
      change get? (M := GMap K) _ j = some dv
      rw [Heap.get?_op, get?_singleton_ne (Ne.symm h)]
      exact hj)
    exact ⟨v'', tk', ha, he, (lookup_insert_ne h).trans hm⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_frag_core_id]
instance tkmapViewFrag_coreId (k : K) (v : V) : CoreId (tkmapViewFrag k .pub v) := by
  haveI : CoreId (toTgkR .pub) := ⟨rfl⟩
  unfold tkmapViewFrag
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_view_cmra_discrete]
instance tkmapView_cmra_discrete [OFE.Discrete V] : ORA.Discrete (TkmapView K V) :=
  inferInstance

end Lemmas

end ViewTypes

open Iris.BI Iris.ProofMode Algebra BigSepM GMap
local bi (IProp GF)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmapG]
class TkmapG (GF : BundledGFunctors) (K V : Type)
    [DecidableEq K] [Pos.Countable K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] where
  tkmapInG : ElemG GF (constOF (TkmapView K (DiscreteO V)))

attribute [rocq_alias simuliris.tree_borrows.tkmap_view.TkMapG] TkmapG.mk
attribute [rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_inG] TkmapG.tkmapInG
attribute [reducible, instance] TkmapG.tkmapInG

@[rocq_alias simuliris.tree_borrows.tkmap_view.«tkmapΣ»]
def tkmapSig (K V : Type) [DecidableEq K] [Pos.Countable K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] :
    List GFunctor.{0,0,0} :=
  [⟨constOF (TkmapView K (DiscreteO V))⟩]

@[instance, rocq_alias simuliris.tree_borrows.tkmap_view.«subG_tkmapΣ»]
opaque subG_tkmapSig (GF : BundledGFunctors) (K V : Type)
    [DecidableEq K] [Pos.Countable K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [SubG (tkmapSig K V) GF] : TkmapG GF K V :=
  ⟨SubG.elem (fs := tkmapSig K V) 0 (Nat.zero_lt_succ _) rfl⟩

/-- The discrete value OFE is a wrapper in Iris-Lean. -/
def tkmapDiscrete {V : Type} (x : TagKind × V) : TagKind × DiscreteO V := (x.1, ⟨x.2⟩)

theorem tkmapDiscrete_injective {V : Type} : Function.Injective (tkmapDiscrete (V := V)) := by
  intro a b h
  exact congrArg (fun v : TagKind × DiscreteO V => (v.1, v.2.car)) h

variable {GF : BundledGFunctors} {K V : Type}
    [DecidableEq K] [Pos.Countable K] [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [TkmapG GF K V]

section Definitions

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_def]
def tkmapAuthDef (γ : GName) (q : Qp) (m : GMap K (TagKind × V)) : IProp GF :=
  iOwn (E := TkmapG.tkmapInG (K := K) (V := V)) γ (tkmapViewAuth q (fmap tkmapDiscrete m))

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_aux]
opaque tkmapAuthAux : Seal (tkmapAuthDef (GF := GF) (K := K) (V := V)) := ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth]
def tkmapAuth := (tkmapAuthAux (GF := GF) (K := K) (V := V)).unseal

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_eq]
theorem tkmapAuth_eq :
    tkmapAuth (GF := GF) (K := K) (V := V) = tkmapAuthDef (GF := GF) (K := K) (V := V) :=
  (tkmapAuthAux (GF := GF) (K := K) (V := V)).seal_eq


@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_def]
def tkmapElemDef (γ : GName) (k : K) (tk : TagKind) (v : V) : IProp GF :=
  iOwn (E := TkmapG.tkmapInG (K := K) (V := V)) γ (tkmapViewFrag k tk (DiscreteO.mk v))

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_aux]
opaque tkmapElemAux : Seal (tkmapElemDef (GF := GF) (K := K) (V := V)) := ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem]
def tkmapElem := (tkmapElemAux (GF := GF) (K := K) (V := V)).unseal

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_eq]
theorem tkmapElem_eq :
    tkmapElem (GF := GF) (K := K) (V := V) = tkmapElemDef (GF := GF) (K := K) (V := V) :=
  (tkmapElemAux (GF := GF) (K := K) (V := V)).seal_eq

end Definitions

scoped notation:80 k:81 " ↪[" γ "]{" tk "} " v:81 => tkmapElem γ k tk v

@[rocq_alias simuliris.tree_borrows.tkmap_view.unseal]
private meta def unsealTkmap : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [tkmapAuth_eq, tkmapAuthDef, tkmapElem_eq, tkmapElemDef]))

local elab "unseal_tkmap" : tactic => unsealTkmap

section Lemmas

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_timeless]
instance tkmapElem_timeless (k : K) (γ : GName) (tk : TagKind) (v : V) :
    Timeless (PROP := IProp GF) (k ↪[γ]{tk} v) := by
  unseal_tkmap
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elems_unseal]
protected theorem tkmapElems_unseal (γ : GName) (m : GMap K (TagKind × V)) :
    ([∗map] k ↦ va ∈ m, k ↪[γ]{va.1} va.2) ==∗
      iOwn (GF := GF) (E := TkmapG.tkmapInG (K := K) (V := V)) γ
        ([^ op map] k ↦ va ∈ m, tkmapViewFrag k va.1 (DiscreteO.mk va.2)) := by
  unseal_tkmap
  iintro H
  by_cases h : m = ∅
  · subst m
    simp only [BigOpM.bigOpM_empty]
    iapply iOwn_unit (γ := γ) (ε := UORA.unit)
  · imodintro
    iapply bigOpM_iOwn _ _ _ h
    iexact H

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_combine_sep_gives]
instance tkmapElem_combineSepGives (k : K) (γ : GName) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    CombineSepGives (PROP := IProp GF) (k ↪[γ]{tk₁} v₁) (k ↪[γ]{tk₂} v₂)
      iprop(⌜✓ (toTgkR tk₁ • toTgkR tk₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := by
    unseal_tkmap
    iintro ⟨H₁, H₂⟩
    icombine H₁ H₂ gives %h
    obtain ⟨hv, he⟩ := (tkmapViewFrag_op_valid_L ..).mp h
    ipureintro
    exact ⟨hv, congrArg DiscreteO.car he⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_valid_2]
theorem tkmapElem_valid_2 (k : K) (γ : GName) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    ⊢ k ↪[γ]{tk₁} v₁ -∗ k ↪[γ]{tk₂} v₂ -∗ ⌜✓ (toTgkR tk₁ • toTgkR tk₂) ∧ v₁ = v₂⌝ := by
  iintro H₁ H₂
  icombine H₁ H₂ gives %h
  exact pure_intro h

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_agree]
theorem tkmapElem_agree (k : K) (γ : GName) (tk₁ tk₂ : TagKind) (v₁ v₂ : V) :
    ⊢ k ↪[γ]{tk₁} v₁ -∗ k ↪[γ]{tk₂} v₂ -∗ ⌜v₁ = v₂⌝ := by
  iintro H₁ H₂
  icombine H₁ H₂ gives %h
  exact pure_intro h.2

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_tk_ne]
theorem tkmapElem_tk_ne (γ : GName) (k₁ k₂ : K) (tk₁ tk₂ : TagKind) (v₁ v₂ : V)
    (h : ¬✓ (toTgkR tk₁ • toTgkR tk₂)) :
    ⊢ k₁ ↪[γ]{tk₁} v₁ -∗ k₂ ↪[γ]{tk₂} v₂ -∗ ⌜k₁ ≠ k₂⌝ := by
  iintro H₁ H₂
  by_cases he : k₁ = k₂
  · subst k₂
    icombine H₁ H₂ gives %h'
    exact False.elim (h h'.1)
  · exact pure_intro he

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_ne_res]
theorem tkmapElem_ne_res (γ : GName) (k₁ k₂ : K) (tk₂ : TagKind) (v₁ v₂ : V) :
    ⊢ k₁ ↪[γ]{.unq .res} v₁ -∗ k₂ ↪[γ]{tk₂} v₂ -∗ ⌜k₁ ≠ k₂⌝ :=
  tkmapElem_tk_ne _ _ _ _ _ _ _ not_valid_excl_op_left

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_ne_act]
theorem tkmapElem_ne_act (γ : GName) (k₁ k₂ : K) (tk₂ : TagKind) (v₁ v₂ : V) :
    ⊢ k₁ ↪[γ]{.unq .act} v₁ -∗ k₂ ↪[γ]{tk₂} v₂ -∗ ⌜k₁ ≠ k₂⌝ :=
  tkmapElem_tk_ne _ _ _ _ _ _ _ not_valid_excl_op_left

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_elem_pub_pers]
instance tkmapElem_pub_pers (γ : GName) (k : K) (v : V) :
    Persistent (PROP := IProp GF) (k ↪[γ]{.pub} v) := by
  unseal_tkmap
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_alloc_strong]
theorem tkmap_alloc_strong (P : GName → Prop) (m : GMap K (TagKind × V)) (hp : PredInfinite P) :
    ⊢ |==> ∃ γ, ⌜P γ⌝ ∗ tkmapAuth γ 1 m ∗ [∗map] k ↦ va ∈ m, k ↪[γ]{va.1} va.2 := by
  unseal_tkmap
  imod iOwn_alloc_strong (E := TkmapG.tkmapInG (K := K) (V := V))
      (tkmapViewAuth 1 (∅ : GMap K (TagKind × DiscreteO V))) P hp.exists_ge with ⟨%γ, %hγ, Hauth⟩
  · exact tkmapViewAuth_valid _
  · iexists γ
    iframe %hγ
    iapply BIUpdate.mono <| sep_mono_right <| bigOpM_iOwn_entail γ _ m
    iapply BIUpdate.mono <| iOwn_op.mp
    iapply iOwn_update $$ Hauth
    have hu := tkmapView_alloc_big (∅ : GMap K (TagKind × DiscreteO V)) (fmap tkmapDiscrete m)
      (LawfulPartialMap.disjoint_empty_right _)
    rw [GMap.union_empty_right, GMap.fmap, BigOpM.bigOpM_map_eq] at hu
    exact hu

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_alloc_strong_empty]
theorem tkmap_alloc_strong_empty (P : GName → Prop) (hp : PredInfinite P) :
    ⊢ |==> ∃ γ, ⌜P γ⌝ ∗ tkmapAuth γ 1 (∅ : GMap K (TagKind × V)) := by
  imod tkmap_alloc_strong P (∅ : GMap K (TagKind × V)) hp with ⟨%γ, H, Hauth, -⟩
  iexists γ
  iframe

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_alloc]
theorem tkmap_alloc (m : GMap K (TagKind × V)) :
    ⊢ |==> ∃ γ, tkmapAuth γ 1 m ∗ [∗map] k ↦ va ∈ m, k ↪[γ]{va.1} va.2 := by
  imod tkmap_alloc_strong (fun _ => True) m PredInfinite.true with ⟨%γ, -, Hmap⟩
  iexists γ
  iexact Hmap

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_alloc_empty]
theorem tkmap_alloc_empty :
    ⊢ |==> ∃ γ, tkmapAuth γ 1 (∅ : GMap K (TagKind × V)) := by
  imod tkmap_alloc (∅ : GMap K (TagKind × V)) with ⟨%γ, Hauth, -⟩
  iexists γ
  iframe

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_timeless]
instance tkmapAuth_timeless (γ : GName) (q : Qp) (m : GMap K (TagKind × V)) :
    Timeless (PROP := IProp GF) (tkmapAuth γ q m) := by
  unseal_tkmap
  infer_instance

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_fractional]
instance tkmapAuth_fractional (γ : GName) (m : GMap K (TagKind × V)) :
    Fractional (PROP := IProp GF) (fun q => tkmapAuth γ q m) where
  fractional p q := by
    unseal_tkmap
    rw [← iOwn_op.to_eq, tkmapViewAuth_frac_op]
    exact .rfl

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_as_fractional]
instance tkmapAuth_asFractional (γ : GName) (q : Qp) (m : GMap K (TagKind × V)) :
    AsFractional (PROP := IProp GF) (tkmapAuth γ q m) ioΦ (fun q => tkmapAuth γ q m) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := tkmapAuth_fractional γ m

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_valid]
theorem tkmapAuth_valid (γ : GName) (q : Qp) (m : GMap K (TagKind × V)) :
    ⊢ tkmapAuth γ q m -∗ ⌜q.val ≤ 1⌝ := by
  unseal_tkmap
  iintro Hauth
  ihave %h := iOwn_cmraValid $$ Hauth
  exact pure_intro ((tkmapViewAuth_frac_valid ..).mp h)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_combine_sep_gives]
instance tkmapAuth_combineSepGives (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    CombineSepGives (PROP := IProp GF) (tkmapAuth γ q₁ m₁) (tkmapAuth γ q₂ m₂)
      iprop(⌜(q₁ + q₂).val ≤ 1 ∧ m₁ = m₂⌝) where
  combine_sep_gives := by
    unseal_tkmap
    iintro ⟨H₁, H₂⟩
    icombine H₁ H₂ gives %h
    obtain ⟨hv, he⟩ := (tkmapViewAuth_frac_op_valid_L ..).mp h
    ipureintro
    exact ⟨hv, fmap_injective tkmapDiscrete_injective he⟩

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_valid_2]
theorem tkmapAuth_valid_2 (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    ⊢ tkmapAuth γ q₁ m₁ -∗ tkmapAuth γ q₂ m₂ -∗ ⌜(q₁ + q₂).val ≤ 1 ∧ m₁ = m₂⌝ := by
  iintro H₁ H₂
  icombine H₁ H₂ gives %h
  exact pure_intro h

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_auth_agree]
theorem tkmapAuth_agree (γ : GName) (q₁ q₂ : Qp) (m₁ m₂ : GMap K (TagKind × V)) :
    ⊢ tkmapAuth γ q₁ m₁ -∗ tkmapAuth γ q₂ m₂ -∗ ⌜m₁ = m₂⌝ := by
  iintro H₁ H₂
  icombine H₁ H₂ gives %h
  exact pure_intro h.2

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_lookup]
theorem tkmap_lookup {γ : GName} {q : Qp} {m : GMap K (TagKind × V)} {k : K}
    {tk : TagKind} {v : V} :
    ⊢ tkmapAuth γ q m -∗ k ↪[γ]{tk} v -∗ ⌜m[k]? = some (tk, v)⌝ := by
  unseal_tkmap
  iintro Hauth Hel
  icombine Hauth Hel gives %h
  ipureintro
  obtain ⟨_, he⟩ := (tkmapView_both_frac_valid_L ..).mp h
  rw [lookup_fmap] at he
  exact Option.map_injective tkmapDiscrete_injective he

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_insert]
theorem tkmap_insert {γ : GName} {m : GMap K (TagKind × V)} (tk : TagKind) (k : K)
    (v : V) (h : m[k]? = none) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m.insert k (tk, v)) ∗ k ↪[γ]{tk} v := by
  unseal_tkmap
  rw [← iOwn_op.to_eq, fmap_insert]
  iapply iOwn_update
  exact tkmapView_alloc _ _ _ _ (by rw [lookup_fmap, h]; rfl)

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_insert_unq_res]
theorem tkmap_insert_unq_res {γ : GName} {m : GMap K (TagKind × V)}
    (k : K) (v : V) (h : m[k]? = none) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m.insert k (.unq .res, v)) ∗ k ↪[γ]{.unq .res} v := by
  iintro Hauth
  imod tkmap_insert (.unq .res) k v h $$ Hauth with ⟨$, Hel⟩
  iframe

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_insert_unq_act]
theorem tkmap_insert_unq_act {γ : GName} {m : GMap K (TagKind × V)}
    (k : K) (v : V) (h : m[k]? = none) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m.insert k (.unq .act, v)) ∗ k ↪[γ]{.unq .act} v := by
  iintro Hauth
  imod tkmap_insert (.unq .act) k v h $$ Hauth with ⟨$, Hel⟩
  iframe

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_insert_pub]
theorem tkmap_insert_pub {γ : GName} {m : GMap K (TagKind × V)}
    (k : K) (v : V) (h : m[k]? = none) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m.insert k (.pub, v)) ∗ k ↪[γ]{.pub} v := by
  iintro Hauth
  imod tkmap_insert .pub k v h $$ Hauth with ⟨$, Hel⟩
  iframe

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_delete]
theorem tkmap_delete {γ : GName} {m : GMap K (TagKind × V)} {tk : TagKind} {k : K} {v : V}
    (ht : tk ≠ .pub) :
    ⊢ tkmapAuth γ 1 m -∗ k ↪[γ]{tk} v ==∗ tkmapAuth γ 1 (m.erase k) := by
  unseal_tkmap
  apply entails_wand
  apply wand_intro
  rw [← iOwn_op.to_eq, fmap_delete]
  apply iOwn_update
  exact tkmapView_delete _ _ _ _ ht

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_update]
theorem tkmap_update {γ : GName} {m : GMap K (TagKind × V)} {tk : TagKind} {k : K} {v : V}
    (w : V) (ht : tk ≠ .pub) :
    ⊢ tkmapAuth γ 1 m -∗ k ↪[γ]{tk} v ==∗ tkmapAuth γ 1 (m.insert k (tk, w)) ∗ k ↪[γ]{tk} w := by
  unseal_tkmap
  apply entails_wand
  apply wand_intro
  rw [← iOwn_op.to_eq, ← iOwn_op.to_eq, fmap_insert]
  apply iOwn_update
  exact tkmapView_update _ _ _ _ _ (DiscreteO.mk w) ht

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_update_strong]
theorem tkmap_update_strong {γ : GName} {m : GMap K (TagKind × V)} {tk : TagKind} {k : K} {v : V}
    (tk' : TagKind) (w : V) (ht : tk ≠ .pub) :
    ⊢ tkmapAuth γ 1 m -∗ k ↪[γ]{tk} v ==∗ tkmapAuth γ 1 (m.insert k (tk', w)) ∗ k ↪[γ]{tk'} w := by
  unseal_tkmap
  apply entails_wand
  apply wand_intro
  rw [← iOwn_op.to_eq, ← iOwn_op.to_eq, fmap_insert]
  apply iOwn_update
  exact tkmapView_update _ _ _ _ _ (DiscreteO.mk w) ht

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_lookup_big]
theorem tkmap_lookup_big {γ : GName} {q : Qp} {m : GMap K (TagKind × V)}
    (m₀ : GMap K (TagKind × V)) :
    ⊢ tkmapAuth γ q m -∗ ([∗map] k ↦ va ∈ m₀, k ↪[γ]{va.1} va.2) -∗ ⌜m₀ ⊆ m⌝ := by
  iintro Hauth Hfrag
  simp only [Subset, PartialMap.submap]
  iintro %k %va %he
  rcases va with ⟨tk, v⟩
  iapply tkmap_lookup $$ Hauth [Hfrag]
  iapply bigSepM_lookup he $$ Hfrag

@[rocq_alias simuliris.tree_borrows.tkmap_view.tkmap_insert_big]
theorem tkmap_insert_big {γ : GName} {m : GMap K (TagKind × V)} (m' : GMap K (TagKind × V))
    (hd : PartialMap.disjoint m' m) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m' ∪ₘ m) ∗ [∗map] k ↦ va ∈ m', k ↪[γ]{va.1} va.2 := by
  unseal_tkmap
  apply entails_wand
  refine Entails.trans ?_ (BIUpdate.mono (sep_mono_right (bigOpM_iOwn_entail γ _ m')))
  rw [← iOwn_op.to_eq]
  apply iOwn_update
  have hu := tkmapView_alloc_big (fmap tkmapDiscrete m) (fmap tkmapDiscrete m')
    (LawfulPartialMap.disjoint_map hd)
  have hmap : fmap tkmapDiscrete (m' ∪ₘ m) = fmap tkmapDiscrete m' ∪ₘ fmap tkmapDiscrete m :=
    LawfulPartialMap.map_union
  rw [← hmap, GMap.fmap, GMap.fmap, GMap.fmap, BigOpM.bigOpM_map_eq] at hu
  exact hu

end Lemmas
end Simuliris.TreeBorrows
