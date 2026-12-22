/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/protected/mutable_reorder_write_down_activated.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Eliminating an overwritten store after activation. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.protected.mutable_reorder_write_down_activated.prot_mutable_reorder_write_down_activated_unopt]
def protMutableReorderWriteDownActivatedUnopt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .mutRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    *{sizeofScalar} x <- #[.int 0] ;;
    let: v1 := ~(.call (.val [.fnPtr (Ident.ofString "post_active")]) (.val [])) in
    *{sizeofScalar} x <- #[.int 42] ;;
    let: v2 := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    *{sizeofScalar} x <- v2 ;;
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    v1)

@[rocq_alias simuliris.tree_borrows.examples.protected.mutable_reorder_write_down_activated.prot_mutable_reorder_write_down_activated_opt]
def protMutableReorderWriteDownActivatedOpt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .mutRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    *{sizeofScalar} x <- #[.int 0] ;;
    let: v1 := ~(.call (.val [.fnPtr (Ident.ofString "post_active")]) (.val [])) in
    let: v2 := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    *{sizeofScalar} x <- v2 ;;
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    v1)

@[rocq_alias simuliris.tree_borrows.examples.protected.mutable_reorder_write_down_activated.prot_mutable_reorder_write_down_activated]
theorem protMutableReorderWriteDownActivated : ⊢ logRel protMutableReorderWriteDownActivatedOpt protMutableReorderWriteDownActivatedUnopt := by
  unfold protMutableReorderWriteDownActivatedOpt protMutableReorderWriteDownActivatedUnopt newPlace retagPlace sizeofScalar
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  sim_apply .initCall .initCall using sim_init_call as %c Hcall
  sim_pures

  source_bind (newPlace _ _)
  iapply sourceRed_safe_reach (Λ := borLang) _ _ _ _
    (fun P σ => newPlace_safe_reach P σ 1 rs)
  iintro %h
  obtain ⟨vs, rfl, hsize⟩ := h
  obtain ⟨vs, rfl⟩ := List.length_eq_one_iff.mp hsize
  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hv⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hv
  obtain ⟨vt, rfl⟩ := List.length_eq_one_iff.mp hlen
  iapply sourceRed_base (Λ := borLang)
  imodintro
  to_sim
  sim_expr_simpl
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local 1 [vt] [vs] π _ $$ %rfl
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  have hread (z : Int) (s : Scalar) : readRange z 1 (listToHeaplet [s] z) = some [s] := by
    rw [read_range_heaplet_to_list z z 1 _ (Int.le_refl _), Int.sub_self]
    rfl
  have hwrite (z : Int) (s v : Scalar) : writeRange z z [s] [v] = some [s] := by
    rw [writeRange, ite_eq_left ⟨Int.le_refl _, Int.le_refl _⟩, Int.sub_self]
    rfl
  target_apply (.copy _) using target_copy_local [vt] [vt] 1 l l t _ (hread ..) rfl $$ Htag Ht
    as Ht Htag
  source_apply (.copy _) using source_copy_local [vs] [vs] 1 l l t π _ (hread ..) rfl $$ Htag Hs
    as Hs Htag
  sim_bind (.retag _ _ _ _ _ _) (.retag _ _ _ _ _ _)
  discr_source
  rename_i c' ot i he _
  cases he
  icases valueRel_singleton_source $$ Hv with ⟨%sc, %he, #Hsc⟩
  cases he
  icases scRel_ptr_source $$ Hsc with ⟨%he, Htagged⟩
  subst vt
  iapply sim_retag_fnentry 1 i i ot c .mutRef .tyFrz (.unq .res) ∅ π _ rfl $$ Hsc Hcall
  iintro %ti %vₜ %vₛ %_ %hvt %hvs Hcall #Hvr Hti Hit His
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs
  rw [seqLocMap, seqLocMap, shiftLoc_zero_nat,
    show pointerKindToAccessEnsuring .mutRef = .strongly from rfl]
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures

  let L : GMap Loc LogicalProtector := Std.ExtTreeMap.insert ∅ i (.ensuringAccess .strongly)
  let M : CallSet := Std.ExtTreeMap.insert ∅ ti L
  have hL : ∀ off, Range'Contains (i.2, 1) off →
      ∃ ae, L[(i.1, off)]? = some (.ensuringAccess ae) := by
    intro off h
    obtain rfl : off = i.2 := by dsimp [Range'Contains, Loc'] at h ⊢; omega
    exact ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩
  have hM : M[ti]? = some L := Std.ExtTreeMap.getElem?_insert_self

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_finish
  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  target_pures
  sim_apply (.write _ _) (.write _ _) using sim_write_activate_protected π i ti 1 .res [a] [b]
    [.int 0] [.int 0] _ c M rfl rfl rfl ?_ $$ Hti Hit His Hcall as Hti Hit His Hcall
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [shiftLoc_zero_nat]
    exact ⟨_, L, hM, Std.ExtTreeMap.getElem?_insert_self⟩
  sim_pures

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · iapply (rrel_valueRel ..).mpr
    iapply valueRel_empty
  iintro %rt1 %rs1 #Hsame1
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  have hwriteProt (z : Int) (s v : Scalar) : writeRange z z [s] [v] = some [s] := by
    rw [write_range_to_to_list z z [s] [v] ⟨Int.le_refl _, Int.le_refl _⟩, Int.sub_self]
    rfl
  source_apply (.write (.place _ _ _) _) using source_write_protected_active _ [.int 42] 1 i i
    [.int 42] ti π _ c M L (by decide) (hwriteProt ..) rfl rfl hL hM
    $$ Hcall Hti His as His Hti Hcall
  source_pures
  source_finish

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · iapply (rrel_valueRel ..).mpr
    iapply valueRel_empty
  iintro %rt2 %rs2 #Hsame2
  sim_pures

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.write _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => safe_implies_write_place_result P i ti 1 σ rs2)
  iintro %h
  obtain ⟨v₂, rfl, hlen₂⟩ := h
  cases rt2
  case place =>
    iexfalso
    dsimp only [rrel]
    iexact Hsame2
  rename_i v₁
  rw [(rrel_valueRel v₁ v₂).to_eq]
  ihave %hlen₁ := valueRel_length $$ Hsame2
  obtain ⟨zₛ, rfl⟩ := List.length_eq_one_iff.mp hlen₂
  obtain ⟨zₜ, rfl⟩ := List.length_eq_one_iff.mp hlen₁
  simp only [ofResult.eq_1]
  source_apply (.write (.place _ _ _) _) using source_write_protected_active _ [zₛ] 1 i i
    [zₛ] ti π _ c M L (by decide) (hwriteProt ..) rfl rfl hL hM
    $$ Hcall Hti His as His Hti Hcall
  source_pures
  source_finish
  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  target_pures
  target_apply (.write (.place _ _ _) _) using target_write_protected_active _ [zₜ] 1 i i
    [zₜ] ti _ c M L (by decide) (hwriteProt ..) rfl rfl hL hM
    $$ Hcall Hti Hit as Hit Hti Hcall
  target_pures
  target_finish

  sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
  sim_pures
  to_sim
  iapply sim_make_unique_public i ti .act [zₛ] [zₜ] π _ _ _ c M L hM $$ Hit His Hti Hcall []
  · iintro -
    iexact Hsame2
  iintro Hti Hcall
  iapply sim_protected_unprotect_public _ (fmap filterUnqWeak L) c ti π _ _ _
    Std.ExtTreeMap.getElem?_insert_self $$ Hcall Hti
  iintro Hc
  dsimp only [M]
  rw [GMap.erase_insert, GMap.erase_insert, GMap.erase_eq_self Std.ExtTreeMap.getElem?_empty]
  sim_apply (.endCall _) (.endCall _) using sim_endcall_own c π _ $$ Hc as
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  iexact Hsame1

@[rocq_alias simuliris.tree_borrows.examples.protected.mutable_reorder_write_down_activated.prot_mutable_reorder_write_down_activated_ctx]
theorem protMutableReorderWriteDownActivated_ctx : CtxRef protMutableReorderWriteDownActivatedOpt protMutableReorderWriteDownActivatedUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact protMutableReorderWriteDownActivated

end Simuliris.TreeBorrows.Examples
