/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/protected/shared_insert_read_coinductive.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.PrimitiveLaws
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.Adequacy
public import Simuliris.TreeBorrows.Examples.Lib

/-! Hoisting a protected shared read ahead of a possibly empty loop. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI Stdpp GMap
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read_coinductive.unprot_shared_insert_read_coinductive_unopt]
def unprotSharedInsertReadCoinductiveUnopt : Expr :=
  tb(let: c := ~(.initCall) in
    let: i := ~(.proj tb(p) tb(#[.int 0])) in
    let: n := ~(.proj tb(p) tb(#[.int 1])) in
    let: "opaque" := ~(.proj tb(p) tb(#[.int 2])) in
    let: env_opaque := ~(.proj tb(p) tb(#[.int 3])) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    let: ctr := ~(newPlace sizeofScalar tb(#[.int 0])) in
    while: ~(.copy tb(ctr)) < n do
      ~(.call tb("opaque") (.conc tb(env_opaque) (.copy tb(*{sizeofScalar} x)))) ;;
      ctr <- ~(.copy tb(ctr)) + #[.int 1]
    od ;;
    ~(.free tb(x)) ;;
    ~(.free tb(ctr)) ;;
    ~(.endCall tb(c)) ;;
    #[.int 42])

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read_coinductive.unprot_shared_insert_read_coinductive_opt]
def unprotSharedInsertReadCoinductiveOpt : Expr :=
  tb(let: c := ~(.initCall) in
    let: i := ~(.proj tb(p) tb(#[.int 0])) in
    let: n := ~(.proj tb(p) tb(#[.int 1])) in
    let: "opaque" := ~(.proj tb(p) tb(#[.int 2])) in
    let: env_opaque := ~(.proj tb(p) tb(#[.int 3])) in
    let: x := ~(newPlace sizeofScalar tb(i)) in
    ~(retagPlace tb(x) .shrRef .tyFrz sizeofScalar .fnEntry tb(c)) ;;
    let: ctr := ~(newPlace sizeofScalar tb(#[.int 0])) in
    let: val := ~(.copy tb(*{sizeofScalar} x)) in
    while: ~(.copy tb(ctr)) < n do
      ~(.call tb("opaque") (.conc tb(env_opaque) tb(val))) ;;
      ctr <- ~(.copy tb(ctr)) + #[.int 1]
    od ;;
    ~(.free tb(x)) ;;
    ~(.free tb(ctr)) ;;
    ~(.endCall tb(c)) ;;
    #[.int 42])

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read_coinductive.unprot_shared_insert_read_coinductive]
theorem unprotSharedInsertReadCoinductive : ⊢ logRel unprotSharedInsertReadCoinductiveOpt unprotSharedInsertReadCoinductiveUnopt := by
  unfold unprotSharedInsertReadCoinductiveOpt unprotSharedInsertReadCoinductiveUnopt newPlace retagPlace sizeofScalar
  log_rel
  iintro %rt %rs #Hrel !> %π -
  sim_pures
  sim_apply .initCall .initCall using sim_init_call as %c Hcall
  sim_pures

  source_bind (.proj _ _)
  cases rs
  case place =>
    dsimp only [ofResult, subst]
    discr_source
    contradiction
  rename_i vs
  dsimp only [ofResult, subst]
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 0] P σ)
  iintro %h
  obtain ⟨k, s0, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 1] P σ)
  iintro %h
  obtain ⟨k, s1, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 2] P σ)
  iintro %h
  obtain ⟨k, s2, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  source_bind (.proj _ _)
  iapply sourceRed_safe_implies (Λ := borLang) _ _ _ _
    (fun P σ => irred_proj_val _ [.int 3] P σ)
  iintro %h
  obtain ⟨k, s3, he, _, hlook⟩ := h
  cases he
  rcases vs with _|⟨sc, vs⟩
  · cases hlook
  cases hlook
  source_proj
  source_pures

  icases rrel_value_source $$ Hrel with ⟨%vt, %he, #Hvr⟩
  subst rt
  ihave %hlen := valueRel_length $$ Hvr
  rcases vt with _|⟨t0, _|⟨t1, _|⟨t2, _|⟨t3, vt⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  to_sim
  sim_expr_simpl
  iterate 4
    target_proj
    target_let
  sim_pures
  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local 1 [t0] [s0] π _ $$ %rfl
    as %t %l %hs %ht Htag Ht Hs
  sim_pures
  have hread (z : Int) (s : Scalar) : readRange z 1 (listToHeaplet [s] z) = some [s] := by
    rw [read_range_heaplet_to_list z z 1 _ (Int.le_refl _), Int.sub_self]
    rfl
  have hwrite (z : Int) (s v : Scalar) : writeRange z z [s] [v] = some [s] := by
    rw [write_range_to_to_list z z [s] [v] ⟨Int.le_refl _, Int.le_refl _⟩, Int.sub_self]
    rfl
  target_apply (.copy _) using target_copy_local [t0] [t0] 1 l l t _ (hread ..) rfl $$ Htag Ht
    as Ht Htag
  source_apply (.copy _) using source_copy_local [s0] [s0] 1 l l t π _ (hread ..) rfl $$ Htag Hs
    as Hs Htag
  simp only [valueRel, BigSepL2.bigSepL2_cons.to_eq]
  icases Hvr with ⟨#H0, #H1, #H2, #H3, -⟩
  sim_bind (.retag _ _ _ _ _ _) (.retag _ _ _ _ _ _)
  discr_source
  rename_i c' ot i he _
  cases he
  icases scRel_ptr_source $$ H0 with ⟨%he, Htagged⟩
  subst t0
  iapply sim_retag_fnentry 1 i i ot c .shrRef .tyFrz .pub ∅ π _ rfl $$ H0 Hcall
  iintro %ti %vₜ %vₛ %_ %hvt %hvs Hcall #Hvx #Hti Hit His
  rw [seqLocMap, seqLocMap,
    show pointerKindToAccessEnsuring .shrRef = .strongly from rfl]
  iapply simExpr_base (Λ := borLang)
  target_apply (.write _ _) using target_write_local _ _ 1 l l [.ptr i ti] t _
    (hwrite ..) rfl rfl $$ Htag Ht as Ht Htag
  source_apply (.write _ _) using source_write_local _ _ 1 l l [.ptr i ti] t π _
    (hwrite ..) rfl $$ Htag Hs as Hs Htag
  sim_pures
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvt
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs

  let L : GMap Loc LogicalProtector :=
    Std.ExtTreeMap.insert ∅ (i +ₗ (0 : Nat)) (.ensuringAccess .strongly)
  let M : CallSet := Std.ExtTreeMap.insert ∅ ti L
  have hL : ∀ off, Range'Contains (i.2, 1) off →
      ∃ ae, L[(i.1, off)]? = some (.ensuringAccess ae) := by
    intro off h
    obtain rfl : off = i.2 := by dsimp [Range'Contains, Loc'] at h ⊢; omega
    simp [L, shiftLoc]
  have hM : M[ti]? = some L := Std.ExtTreeMap.getElem?_insert_self

  sim_apply (newPlace _ _) (newPlace _ _) using sim_new_place_local 1 [.int 0] [.int 0] π _ $$ %rfl
    as %tc %lc %hcs %hct Hctr Htc Hsc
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

  sim_bind (.while_ _ _) (.while_ _ _)
  let inv : IProp GF := iprop(∃ ctr : Int,
    lc ↦s∗[.local_]{tc} [.int ctr] ∗ lc ↦t∗[.local_]{tc} [.int ctr] ∗ tc $$ᵏ .local_ ∗
    l ↦s∗[.local_]{t} [.ptr i ti] ∗ l ↦t∗[.local_]{t} [.ptr i ti] ∗ t $$ᵏ .local_ ∗
    i ↦s∗[.pub]{ti} [b] ∗ i ↦t∗[.pub]{ti} [a] ∗ c @@ M)
  iapply sim_while_while inv $$ [Hsc Htc Hctr Hs Ht Htag His Hit Hcall]
  · unfold inv
    iexists (0 : Int)
    iframe Hsc Htc Hctr Hs Ht Htag His Hit Hcall
  unfold inv
  iintro !> ⟨%ctr, Hsc, Htc, Hctr, Hs, Ht, Htag, His, Hit, Hcall⟩
  target_apply (.copy (.place _ _ _)) using target_copy_local _ [.int ctr] 1 lc lc tc _
    (hread ..) rfl $$ Hctr Htc as Htc Hctr
  target_pures
  target_finish
  source_apply (.copy (.place _ _ _)) using source_copy_local _ [.int ctr] 1 lc lc tc π _
    (hread ..) rfl $$ Hctr Hsc as Hsc Hctr
  source_pures
  source_finish
  sim_bind (.binOp .lt _ _) (.binOp .lt _ _)
  rw [← show ofResult (.val [.int ctr]) = Expr.val [.int ctr] from rfl,
    ← show ofResult (.val [s1]) = Expr.val [s1] from rfl]
  iapply sim_safe_implies (Λ := borLang) _ _ _ _ _
    (fun P σ => safe_implies_lt (.val [.int ctr]) (.val [s1]) P σ)
  iintro %h
  obtain ⟨z₁, n, he, he'⟩ := h
  cases he
  cases he'
  cases t1 <;> rw [scRel.eq_def (GF := GF) _ (.int n)] <;> try (iexfalso; iexact H1)
  ihave %heq := H1
  subst_vars
  rename_i n
  sim_pures
  iapply simExpr_base (Λ := borLang)
  cases htest : decide (ctr < n)
  case true =>
    dsimp only [scOfBool, ofResult]
    source_case
    source_pures
    target_case
    target_pures
    source_apply (.copy (.place _ _ _)) using source_copy_local _ [.ptr i ti] 1 l l t π _
      (hread ..) rfl $$ Htag Hs as Hs Htag
    source_pures
    source_bind (.copy _)
    iapply source_copy_protected [b] [b] 1 i i ti π _ c .pub M L
      (by decide) (hread ..) rfl hL hM $$ Hcall Hti His
    iintro His - Hcall
    source_finish
    sim_pures

    source_bind (.call _ _)
    discr_source
    rename_i fn he
    cases he
    icases scRel_fnPtr_source $$ H2 with %ht2
    subst t2
    iapply sourceRed_base (Λ := borLang)
    imodintro
    to_sim
    rw [← show ofResult (.val ([t3] ++ [a])) = Expr.val ([t3] ++ [a]) from rfl,
      ← show ofResult (.val ([s3] ++ [b])) = Expr.val ([s3] ++ [b]) from rfl]
    sim_apply (.call _ _) (.call _ _) using sim_call fn (.val _) (.val _) as
    · dsimp only [rrel]
      simp only [List.singleton_append, valueRel, BigSepL2.bigSepL2_cons.to_eq]
      iframe H3 Hvx
    iintro %rt' %rs' -
    sim_pures

    target_apply (.copy (.place _ _ _)) using target_copy_local _ [.int ctr] 1 lc lc tc _
      (hread ..) rfl $$ Hctr Htc as Htc Hctr
    target_pures
    target_apply (.write (.place _ _ _) _) using target_write_local _ _ 1 lc lc [.int (ctr + 1)] tc _
      (hwrite ..) rfl rfl $$ Hctr Htc as Htc Hctr
    target_finish
    source_apply (.copy (.place _ _ _)) using source_copy_local _ [.int ctr] 1 lc lc tc π _
      (hread ..) rfl $$ Hctr Hsc as Hsc Hctr
    source_pures
    source_apply (.write (.place _ _ _) _) using source_write_local _ _ 1 lc lc [.int (ctr + 1)] tc π _
      (hwrite ..) rfl $$ Hctr Hsc as Hsc Hctr
    source_finish
    sim_pures
    iapply simExpr_base (Λ := borLang)
    iright
    isplit
    · exact pure_intro rfl
    isplit
    · exact pure_intro rfl
    iexists (ctr + 1)
    iframe Hsc Htc Hctr Hs Ht Htag His Hit Hcall
  case false =>
    dsimp only [scOfBool, ofResult]
    source_case
    target_case
    iapply simExpr_base (Λ := borLang)
    ileft
    sim_pures
    sim_apply (.free _) (.free _) using sim_free_local l t 1 _ _ _ π rfl rfl $$ Htag Ht Hs as Htag
    sim_pures
    sim_apply (.free _) (.free _) using sim_free_local lc tc 1 _ _ _ π rfl rfl $$ Hctr Htc Hsc
      as Hctr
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
    dsimp only [rrel, valueRel]
    iapply BigSepL2.bigSepL2_cons.mpr
    isplit
    · exact pure_intro rfl
    iapply BigSepL2.bigSepL2_nil.mpr
    itrivial

@[rocq_alias simuliris.tree_borrows.examples.protected.shared_insert_read_coinductive.unprot_shared_insert_read_coinductive_ctx]
theorem unprotSharedInsertReadCoinductive_ctx : CtxRef unprotSharedInsertReadCoinductiveOpt unprotSharedInsertReadCoinductiveUnopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact unprotSharedInsertReadCoinductive

end Simuliris.TreeBorrows.Examples
