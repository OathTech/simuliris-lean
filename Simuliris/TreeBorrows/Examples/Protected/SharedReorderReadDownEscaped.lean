/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/protected/shared_reorder_read_down_escaped.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Examples.Lib
public import Simuliris.TreeBorrows.Adequacy

/-! Moving a shared read after a call that receives the pointer. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_reorder_read_down_escaped.prot_shared_reorder_read_down_escaped_unopt]
def protSharedReorderReadDownEscapedUnopt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    let: v := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy tb(x))) ;;
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_reorder_read_down_escaped.prot_shared_reorder_read_down_escaped_opt]
def protSharedReorderReadDownEscapedOpt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.copy tb(x))) ;;
    let: v := ~(.copy tb(*{sizeofScalar} x)) in
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    v)

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_reorder_read_down_escaped.prot_shared_reorder_read_down_escaped]
theorem protSharedReorderReadDownEscaped : ⊢ logRel protSharedReorderReadDownEscapedOpt protSharedReorderReadDownEscapedUnopt := by
  unfold protSharedReorderReadDownEscapedOpt protSharedReorderReadDownEscapedUnopt newPlace retagPlace sizeofScalar
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  sim_apply .initCall .initCall using sim_init_call as %c Hcall
  sim_pures

  source_bind (newPlace _ _)
  rw [subst_result _ _ rs]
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
  iapply sim_retag_fnentry 1 i i ot c .shrRef .tyFrz .pub ∅ π _ rfl $$ Hsc Hcall
  iintro %ti %vₜ %vₛ %_ %hvt %hvs Hcall #Hvr #Hti Hit His
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs
  rw [seqLocMap, seqLocMap,
    show pointerKindToAccessEnsuring .shrRef = .strongly from rfl]
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures

  let L : GMap Loc LogicalProtector :=
    Std.ExtTreeMap.insert ∅ (i +ₗ (0 : Nat)) (.ensuringAccess .strongly)
  let M : CallSet := Std.ExtTreeMap.insert ∅ ti L
  have hL : ∀ off, Range'Contains (i.2, 1) off →
      ∃ ae, L[(i.1, off)]? = some (.ensuringAccess ae) := by
    intro off h
    obtain rfl : off = i.2 := by dsimp [Range'Contains, Loc'] at h ⊢; omega
    simp [L, shiftLoc]
  have hM : M[ti]? = some L := Std.ExtTreeMap.getElem?_insert_self

  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  source_pures
  source_bind (.copy _)
  iapply source_copy_protected [b] [b] 1 i i ti π _ c .pub M L
    (by decide) (hread ..) rfl hL hM $$ Hcall Hti His
  iintro His - Hcall
  source_finish
  sim_pures

  target_apply (.copy _) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  source_apply (.copy _) using source_copy_local _ [.ptr i ti] 1 l l t π _
    (hread ..) rfl $$ Htag Hs as Hs Htag
  sim_pures
  rw [← show ofResult (.val [.ptr i ti]) = Expr.val [.ptr i ti] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val [.ptr i ti]) (.val [.ptr i ti]) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_singleton.mpr
    dsimp only [scRel]
    iframe Hti
    isplit <;> exact pure_intro rfl
  iintro %rt' %rs' -
  sim_pures

  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.ptr i ti] 1 l l t _
    (hread ..) rfl $$ Htag Ht as Ht Htag
  target_pures
  target_bind (.copy _)
  iapply target_copy_protected [a] [a] 1 i i ti _ c .pub M L
    (by decide) (hread ..) rfl hL hM $$ Hcall Hti Hit
  iintro Hit - Hcall
  target_finish
  sim_pures

  sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
  sim_pures
  to_sim
  iapply sim_protected_unprotect_public M L c ti π _ _ _ hM $$ Hcall Hti
  iintro Hc
  dsimp only [M]
  rw [GMap.erase_insert, GMap.erase_eq_self Std.ExtTreeMap.getElem?_empty]
  sim_apply (.endCall _) (.endCall _) using sim_endcall_own c π _ $$ Hc as
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  iexact Hvr

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_reorder_read_down_escaped.prot_shared_reorder_read_down_escaped_ctx]
theorem protSharedReorderReadDownEscaped_ctx : CtxRef protSharedReorderReadDownEscapedOpt protSharedReorderReadDownEscapedUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact protSharedReorderReadDownEscaped

end Simuliris.TreeBorrows.Examples
