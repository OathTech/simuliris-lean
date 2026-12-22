/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/protected/shared_insert_read.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Inserting an unconditional read before a test of the call result. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read.prot_shared_insert_read_unopt]
def protSharedInsertReadUnopt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    let: tst := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    let: result := if: tst ≤ #[.int 0] then ~(.copy tb(*{sizeofScalar} x)) else tst in
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    result)

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read.prot_shared_insert_read_opt]
def protSharedInsertReadOpt : Expr :=
  tb(let: c := ~(.initCall) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    let: tst := ~(.call (.val [.fnPtr (Ident.ofString "f")]) (.val [])) in
    let: v := ~(.copy tb(*{sizeofScalar} x)) in
    let: result := if: tst ≤ #[.int 0] then v else tst in
    ~(.free tb(x)) ;;
    ~(.endCall tb(c)) ;;
    result)

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read.prot_shared_insert_read]
theorem protSharedInsertRead : ⊢ logRel protSharedInsertReadOpt protSharedInsertReadUnopt := by
  unfold protSharedInsertReadOpt protSharedInsertReadUnopt newPlace retagPlace sizeofScalar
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

  rw [← show ofResult (.val []) = Expr.val [] from rfl]
  sim_apply (.call _ _) (.call _ _) using sim_call _ (.val []) (.val []) as
  · dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_nil.mpr
    itrivial
  iintro %rt' %rs' #Hfres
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
  simp only [subst_result]
  source_bind (.binOp _ _ _)
  rw [← show ofResult (.val [.int 0]) = Expr.val [.int 0] from rfl]
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => safe_implies_le rs' (.val [.int 0]) P σ)
  iintro %h
  obtain ⟨z, z₂, rfl, he⟩ := h
  cases he
  rcases rt' with (_|⟨s, _|⟨d, ds⟩⟩)|⟨p, q, n⟩
  · dsimp only [rrel, valueRel]
    ihave %hn := BigSepL2.bigSepL2_length $$ Hfres
    cases hn
  rotate_left
  · dsimp only [rrel, valueRel]
    ihave %hn := BigSepL2.bigSepL2_length $$ Hfres
    cases hn
  · iexfalso
    dsimp only [rrel]
    iexact Hfres
  dsimp only [rrel, valueRel]
  icases BigSepL2.bigSepL2_cons.mp $$ Hfres with ⟨Hf, -⟩
  cases s <;> dsimp only [scRel] <;> try (iexfalso; iexact Hf)
  ihave %hz := Hf
  subst_vars
  rename_i n
  sim_pures
  target_pures
  sim_pures
  cases htest : decide (n ≤ 0)
  case true =>
    dsimp only [scOfBool]
    target_case
    source_case
    sim_pures
    source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
      (hread ..) rfl $$ Htag Hs as Hs Htag
    source_pures
    source_bind (.copy _)
    iapply source_copy_protected [b] [b] 1 i i ti π _ c .pub M L
      (by decide) (hread ..) rfl hL hM $$ Hcall Hti His
    iintro His - Hcall
    source_finish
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
  case false =>
    dsimp only [scOfBool]
    target_case
    source_case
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
    iapply BigSepL2.bigSepL2_singleton.mpr
    exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read.prot_shared_insert_read_ctx]
theorem protSharedInsertRead_ctx : CtxRef protSharedInsertReadOpt protSharedInsertReadUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact protSharedInsertRead

end Simuliris.TreeBorrows.Examples
