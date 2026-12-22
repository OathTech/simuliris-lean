# Finding the paper results

These are the Lean names for the landmarks in the two upstream paper
indexes at [669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9).
Follow a module link and search for the name. The adjacent `rocq_alias`
gives the qualified source name. For a file-by-file comparison and the
encoding differences, see [the porting guide](PORTING.md).

## Simuliris

The first column follows Gäher et al., [Simuliris (POPL 2022)](https://iris-project.org/pdfs/2022-popl-simuliris.pdf).
Where the numbers differ, parentheses give the references in the
[Rocq index](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/README.md).

In a refinement the target comes first. For example, §2.1 replaces a
load from a fresh cell with its known value. Start at `ex_2_1_opt` and
`ex_2_1_unopt`, compare the local proofs `ex_2_1` and `ex_2_1_log`, then
follow `ex_2_1_ctx` through simple-invariant adequacy. The
[README example](README.md#try-a-proof) uses that result.

| Paper | Module | Lean declarations |
| --- | --- | --- |
| §2, Figure 2 | [SimuLang grammar](Simuliris/SimuLang/Lang.lean) | `Expr`, `Val`, `Prog`, `EctxItem`, `Ectx` in `SimpLang` |
| §§2.1–2.4 | [Simple invariant examples](Simuliris/SimuLang/SimpleInv/Examples/Paper.lean) | `ex_2_1`, `ex_2_2_1`, `ex_2_2_2`, `ex_2_3`, `ex_2_4` and their `_log` and `_ctx` results |
| Figures 3 and 5, §§2.2–2.4 | [Derived rules](Simuliris/SimuLang/SimpleInv/Examples/Derived.lean) | `sim_bind`, `sim_frame`, `sim_insert_bij`, `sim_load_public`, `sim_src_safe`, `safe_div_int_nonzero`, `sim_while_simple`, `sim_while` |
| Figure 4 | [Value relation](Simuliris/SimuLang/GenValRel.lean) and [simple invariant](Simuliris/SimuLang/SimpleInv/Inv.lean) | The scoped notation `val_rel` expands to `genValRel locRel`. |
| Figures 8 and 9 (7 and 8) | [Non-atomic rules](Simuliris/SimuLang/NaInv/Examples/Derived.lean) | `sim_exploit_store`, `sim_exploit_load`, `sim_exploit_release`, `sim_load_sc_public`, `sim_load_na_public`, `sim_store_sc_public`, `sim_call` |
| §3.2 and footnote 11 (8) | [Eliminating a load](Simuliris/SimuLang/NaInv/Examples/Paper.lean) | `load_na_sc_sim`, `load_na_sc_log`, `load_na_sc_ctx`, then `load_na_log` and `load_na_ctx` for a read-only expression |
| §§1 and 3.3 | [Hoisting](Simuliris/SimuLang/NaInv/Examples/Paper.lean) and [the variant with deallocation](Simuliris/SimuLang/NaInv/Examples/DataRaces.lean) | The first uses `hoist_load_both_log`. In the second, `data_races.v:100,545–551` calls the proof `hoist_load_both_sim`. Both conclude with `hoist_load_both_ctx` in their respective namespaces. |
| §4 | [Behavior](Simuliris/Simulation/Behavior.lean) and [SimuLang contexts](Simuliris/SimuLang/Behavior.lean) | `HasBeh`, `BehRef`, `ProgRefAlt`, `prog_ref_equiv`, `ProgRef` and `SimuLang.CtxRef` |
| §4 | [Structural rule](Simuliris/SimuLang/LogRelStructural.lean) and [logical relation](Simuliris/Simulation/GenLogRel.lean) | In `LogRelStructural`, the local notation `lrel` specializes `genLogRel` to `genValRel locRel` and the thread ownership parameter `threadOwn`. |
| Theorems 4.1 and 4.2 | [Non-atomic reflexivity and compatibility](Simuliris/SimuLang/NaInv/Refl.lean) | `logRel_refl`, `logRel_ctx` |
| Figure 12 (11) | [Open simulation](Simuliris/Simulation/Slsls.lean) | `simExprInner`, `leastDef`, `greatestDef`, `simExpr_fixpoint` |
| §5 | [Quadruples](Simuliris/SimuLang/Hoare.lean), [source safety](Simuliris/Simulation/Lifting.lean) and [program relation](Simuliris/Simulation/GenLogRel.lean) | `hoareSim`, `SafeImplies`, `progRel` |
| Lemma 5.1 | [Closed simulation](Simuliris/Simulation/ClosedSim.lean) and [adequacy](Simuliris/Simulation/Adequacy.lean) | `csimExprInner`, `closedGreatestDef`, `open_to_closed_call`, `msim`, `slsls_adequacy` |
| Statement 4.3 and Theorem 5.2 | [Non-atomic adequacy](Simuliris/SimuLang/NaInv/Adequacy.lean) and [simple adequacy](Simuliris/SimuLang/SimpleInv/Adequacy.lean) | `NaInv.logRel_adequacy` for 4.3 and 5.2, `SimpleInv.logRel_adequacy` for 5.2 |
| §6 | [Bijection](Simuliris/SimuLang/Heapbij.lean) and [simple invariant](Simuliris/SimuLang/SimpleInv/Inv.lean) | `heapbijInterp`, `simpleInv` |
| §6 | [Non-atomic accesses](Simuliris/SimuLang/NaInv/NaLocs.lean) and [invariant](Simuliris/SimuLang/NaInv/Inv.lean) | `AllocRelPred`, `NaLocsWf`, `naLocsWf_store`, `naBijInterp`, `sim_bij_exploit_store` |
| §7, Figure 14 (12) | [Stacked Borrows adequacy](Simuliris/StackedBorrows/Adequacy.lean), [moving a read](Simuliris/StackedBorrows/Examples/Opt1.lean) and [loop](Simuliris/StackedBorrows/Examples/Coinductive.lean) | `logRel_adequacy`, `sim_opt1'`, `sim_opt1'_ctx`, `sim_loop_ctx` |
| §8 | [Weak memory examples](Simuliris/SimuLang/NaInv/Examples/ProgramTransformationsInWeakMemoryModels.lean) | `E_RaR_sim`, `E_RaW_sim`, `E_WaR_sim`, `E_WbW_sim`, `E_IR_sim`, `R_RR_sim`, `R_WW_sim`, `R_WR_sim`, `R_RW_sim` |

## Tree Borrows

The first column follows Villani et al., [Tree Borrows (PLDI 2025)](https://iris-project.org/pdfs/2025-pldi-treeborrows.pdf).
Parentheses give the example numbers in the
[Rocq index](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/theories/tree_borrows/README.md).
The example proofs live in `Simuliris.TreeBorrows.Examples` except for
the sequential read swap in `Simuliris.TreeBorrows.ReadReadReorder`.

| Paper | Module | Lean declarations |
| --- | --- | --- |
| §§2–3 | [Trees](Simuliris/TreeBorrows/Tree.lean), [states](Simuliris/TreeBorrows/LangBase.lean) and [transitions](Simuliris/TreeBorrows/BorSemantics.lean) | `Tree`, `Permission`, `ProtStrong`, `relDec`, `applyAccessPermInner`, `applyAccessPerm` |
| Example 1 | [Mutable read deletion](Simuliris/TreeBorrows/Examples/Unprotected/MutableDeleteRead.lean) | `unprotMutableDeleteRead_ctx` models the same optimization with two unknown calls and the stored value 42. |
| Example 15 (14) | [Protected loop](Simuliris/TreeBorrows/Examples/Protected/SharedInsertReadCoinductive.lean) | The file at the pin is `examples/protected/shared_insert_read_coinductive.v`. The theorem keeps the source prefix in `unprotSharedInsertReadCoinductive_ctx` despite using a protector. |
| Example 17 (16) | [Shared read deletion](Simuliris/TreeBorrows/Examples/Unprotected/SharedDeleteReadEscaped.lean) and [permission relation](Simuliris/TreeBorrows/TreesEqual/TreesEqualBase.lean) | `unprotSharedDeleteReadEscaped_ctx`, `PseudoConflicted`, `PermEqUpToC` |
| Example 18 (17) | [Activated write](Simuliris/TreeBorrows/Examples/Protected/MutableReorderWriteUpActivatedPaper.lean) and [ending protection](Simuliris/TreeBorrows/TreesEqual/TreesEqualEndcallLaw.lean) | `protMutableReorderWriteUpActivatedPaper_ctx`, `trees_equal_remove_call` |
| Example 19 (18) | [Sequential equivalence](Simuliris/TreeBorrows/ReadReadReorder/EquivalenceDef.lean) and [read swap](Simuliris/TreeBorrows/ReadReadReorder/ReadReorder.lean) | `EventuallyEqual` and `ReadReadReorder.read_reorder` |
| Program logic | [Unique tags](Simuliris/TreeBorrows/StepLaws/StepsUnique.lean), [ending a call](Simuliris/TreeBorrows/StepLaws/StepsOpt.lean) and [adequacy](Simuliris/TreeBorrows/Adequacy.lean) | `sim_copy`, `sim_write_activate_unprotected`, `sim_write_activate_protected`, `sim_protected_unprotect`, `logRel_adequacy` |

The read swap has a narrower conclusion. Given a well-formed state and
distinct binding names, either read order reaches exactly the same
set of expression and state pairs after four nonforking steps.
The reads may overlap. The proof also excludes early termination.
It allows getting stuck and makes no concurrent refinement claim.
