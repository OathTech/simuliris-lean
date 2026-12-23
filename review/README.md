# Comparing proofs and example programs

This optional report helps reviewers navigate the [port](../PORTING.md).
It reads both compiled libraries, including opaque proofs. Nothing in
the Lean build depends on these tools or on a Rocq installation.
The [review brief](DISCUSSION.md) describes the findings, their fixes and
instructions for the paired client examples in this directory.

## Running the report

Use a fresh checkout of [Simuliris at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9)
with [its dependencies](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/README.md)
available in the shell. The native query uses the Rocq 9.3.0 OCaml API,
`ocamlfind` and the development files for `rocq-runtime.vernac`.
The comparison needs Python 3.9 or later and uses only the standard
library. See [local Rocq setup](#local-rocq-setup) for the tested
versions and a way to install them under `.lake/`.

From the Lean package directory, adjust `src` if you keep the Rocq
checkout elsewhere.

```sh
src="$PWD/.lake/simuliris-rocq"
make -C "$src" -j4
lake --no-cache build
python3 review/compare.py "$src" --programs --extra --trust
python3 review/compare.py "$src" --show simuliris.simulation.adequacy.slsls_adequacy
python3 review/compare.py "$src" --show simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_general
python3 review/compare.py "$src" --programs --show simuliris.simulang.simple_inv.examples.paper.ex_2_1_unopt
```

By default the report lists every Rocq-only reference. Use `--show`
with a paired proof, definition or instance to see just that caller's
shared and differing references. The totals always cover the full
library. Adding `--extra` lists all differences across the library,
including when used with `--show`.
The script creates a temporary directory under `.lake` for the native
query and its output. Run it only with trusted inputs. The script checks
the source digests in the Rocq `.glob` files and the names of the compiled
Lean aliases. Rebuild after edits so all proof bodies are current.

## Reading the output

* The file inventory comes from `_RocqProject` and the Lean file headers.
  The report compares Simuliris library references in `.glob` files with
  imports of the corresponding Lean modules. At the pin, all 1,096
  distinct internal imports match and all 328 `Require Export` edges
  are public. For this check the byte position of a library reference
  in the source identifies its preceding `Require` command. The report
  does not compare import order, duplicates or the transitive
  [visibility of names](../PORTING.md#reading-rocq-names).
  It compares the order of shared names in each `.glob` with the order of `rocq_alias` attributes.
* A compiled pair consists of a Rocq constant and the Lean declaration
  named by the corresponding alias. Syntax and tactic aliases can lack a
  Rocq constant. The source records three further names with no retained
  constant. Two proofs, `target_store_sc` in the derived examples and
  `tkmap_view_make_public` in Stacked Borrows, end in `Abort`. The local
  `foo` checks in Tree Borrows use `Succeed Example`. The report
  flags paired targets with Lean's `_private.` name prefix. A
  `Local Definition` in Rocq still has a qualified name in clients.
* The opacity check asks whether each paired Rocq `OpaqueDef` is a
  theorem or an `opaque` declaration in Lean. It covers proof terms and
  data such as decisions. It does not compare reduction strategies,
  instance priorities or local transparency hints. See the
  [reduction notes](../PORTING.md#reduction).
* For each proof (`prf`), definition (`def`) and instance (`inst`) the
  report traverses the body, including implicit arguments. It follows
  unpaired local helpers and stops at the next paired declaration. It
  counts each distinct reference to a paired `prf` once per caller. It
  excludes the separate type of the caller and references to external
  libraries. An extra reference can be an explicit rewrite where Rocq
  computes, or a proof-mode rule used to change the shape of a goal.
* For example, the adequacy query should show `safe_call_in_prg`,
  `fill_empty`, `sat_forall`, `sat_wand`, `open_to_closed_call` and the
  three `msim` consequences. Check the formation of `msim` with `satFrame`
  in [the proof](../Simuliris/Simulation/Adequacy.lean) itself. The
  definition `sat_frame` and the class projection `sat_mono` fall outside
  the lemma counts.

### Proof references

At the pin, 2,848 paired proofs share 8,791 of 8,917 Rocq lemma
references. There are 126 pairs unique to Rocq and 99 unique to Lean.
The 1,396 definitions and instances share all 506 lemma references
with no differences. The counts describe proof dependencies. They
cannot establish that statements or definitions agree.

A `Missing use` line names a caller and a lemma. Both are still in
the port. For example, the [general tree lookup proof](../Simuliris/TreeBorrows/TreeAccessLaws.lean)
specializes `apply_trees_access_lookup_inout`. The report stops at
that paired lemma, so it counts the specialization and skips the
steps inside the combined proof. Other differences arise because Lean
uses a library law directly or can finish without an intermediate fact.

The table groups all 126 Rocq-only pairs by caller. Use `--show` on
the caller to inspect both sides.

| Pairs | Callers | How the Lean proof differs |
| ---: | --- | --- |
| 9 | [Simulation](../PORTING.md#simulationfairness_adequacyv) and playground | Use list lengths for thread membership and prove the no-magic-values lemmas by contraposition. |
| 4 | [SimuLang load hoisting](../PORTING.md#simulangna_invexamplesdata_racesv) | Drop unused unboxing and distinct-location facts. |
| 4 | [Stacked Borrows freshness](../PORTING.md#stacked_borrowssteps_wfv-and-steps_progressv) | Transfer freshness along the tagged sublist. |
| 7 | Other Stacked Borrows proofs | Omit unused value lengths, state projections and a heap read. |
| 7 | Tree Borrows `bor_lemmas`, `steps_progress`, `steps_wf` | Inspect the inserted subtree directly, use pointwise access success and drop unused preservation facts. |
| 15 | Tree Borrows [logical state](../PORTING.md#tree_borrowslogical_statev) and invariant accessors | Recover ownership by offset and reuse the strict read lemma. |
| 41 | [Tree access](../PORTING.md#tree_borrowstree_access_lawsv-and-tag_protected_lawsv) and location control | Use the combined lookup, tag counts and permission laws. The validation lemma also replaces the conditional rewrite by `if_both_sides_same`. |
| 21 | Tree Borrows `step_laws` | Skip redundant reads and unused facts about lengths, state and tag lookups. The public retag case uses the pointer relation directly. |
| 18 | Tree Borrows `trees_equal` | Use pointwise access success, identify the accessed item by tag equality and keep just the preservation facts needed when ending a call. |

`--extra` lists the 99 Lean-only pairs. This table groups them by
callee, combining the same rule across languages.

| Pairs | Rocq name of the lemma used in Lean | Reason for the additional reference |
| ---: | --- | --- |
| 19 | `tac_sim_to_sim_expr` | [Turn a `sim Φ` goal into `simExpr (liftPost Φ)`](../PORTING.md#simulangproofmodev). |
| 14 | `tac_sim_expr_to_sim` | Turn a `simExpr (liftPost Φ)` goal back into `sim Φ`. |
| 12 | `tac_sim_expr_eval` | Prove the two expression equalities when finishing a step. |
| 21 | `free_vars_result` | [Split a result into the value and place cases](../PORTING.md#stacked_borrowsproofmodev) when closing substitutions in both borrow languages. |
| 6 | `Loc_add` | [Rewrite the offset](../PORTING.md#simulangbasev-and-simulanglocationsv) because Lean cannot reduce `0 + i` for a variable integer. |
| 1 | `W.to_expr_add_substmap` | [Simplify a multi-entry substitution](../PORTING.md#simulangna_invexamplesdata_racesv) in `hoist_load_unknown_sim`. |
| 3 | `active_threads_step`, `active_threads_steps` | An active thread stays active until it takes a step. |
| 2 | `access1_tagged_sublist`, `remove_check_tagged_sublist` | Recover the old tag witness directly. |
| 3 | `every_subtree_eqv_universal`, `exists_subtree_eqv_existential`, `exists_node_iff_exists_root` | The inserted subtree has no children. |
| 2 | `read_range_list_to_heaplet_read_memory_strict`, `list_to_heaplet_lookup_Some` | Recover the memory value for a heaplet entry. |
| 5 | `apply_within_trees_lookup` | Look up the block under a tree update. |
| 4 | `apply_trees_access_lookup_inout`, `apply_trees_access_lookup_same_tag` | Specialize a combined lookup or a write through the same tag. |
| 4 | `preserve_tag_count_contains_2`, `unique_implies_lookup` | Recover the original tag for the reverse lookup. |
| 3 | `rel_this_antisym` | A self relation implies equality of the tags. |

## Inspecting Lean dependencies

After the [default Lean build](../README.md#build-and-check), run the
following from the package directory. Both commands use only Lean.

```sh
lake env lean review/Trust.lean
SIMULIRIS_REVIEW_ALL_PROOFS=1 lake env lean review/Trust.lean
```

The first starts at `Simuliris.slsls_adequacy`. The second selects all
compiled theorems in the `Simuliris` and `SimulirisTest` module trees.
Selecting by defining module includes private proofs, generated theorems
and proofs in other namespaces. For a custom selection, set
`SIMULIRIS_REVIEW_ROOTS` to a file with one fully qualified Lean name
per line. Use only one selector at a time.

The comparison command `python3 review/compare.py "$src" --trust` selects
the paired declarations instead. This includes definitions and instances
and requires the Rocq build.

The report calls Lean's `collectAxioms` for each root. It also walks types,
logical bodies and inductive constructors with `getUsedConstantsAsSet`,
including the imported libraries. It lists each reachable axiom,
`unsafe` or `partial` declaration and each `extern` or `implemented_by`
annotation. The walk records the target of a runtime override separately
and follows the definition used for kernel reduction.

The `SIMULIRIS_REVIEW_ALL_PROOFS=1` command also inspects declarations
outside the proof dependencies in both module trees. Its runtime summary
counts 63 `unsafe` implementations of generated `ctorIdx` functions and
123 `partial` recursion helpers. The report checks each constructor
override against the inductive type and each `_unsafe_rec` name against
a declaration in the same module. Other findings in this scan appear
on lines beginning with `project`.

The compiler generates recursion helpers even for total functions.
A source `partial def` can elaborate to an opaque logical constant and
a separate runtime implementation. Run
`git grep -n 'partial def' -- Simuliris` to inspect the five source uses,
all in tactic code. See `Lean/Elab/PreDefinition/Basic.lean` and
`Lean/Elab/PreDefinition/Main.lean` in the pinned toolchain.

At the pinned versions, the paired declarations and the full set of
Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`.
Neither selection reaches unsafe or partial logical definitions.
The theorem count includes 9,775 library and 1,967 client declarations.

| Starting set | `extern` (all in `Init`) | `implemented_by` | Generated `ctorIdx` | Simuliris `ctorIdx` |
| --- | ---: | ---: | ---: | ---: |
| 5,295 paired declarations | 65 | 77 | 72 | 55 |
| 11,742 Lean theorems | 65 | 84 | 79 | 62 |

All the project overrides are compiler-generated `ctorIdx` definitions.
See `Lean/Meta/Constructions/CtorIdx.lean` in the toolchain for the
case analysis and separate runtime implementation. The five remaining
overrides are Lean's three name constructors, `List.attachWith` and
`Nat.repr`.
Lean 4.36's `native_decide` would introduce an axiom, as described in
`Lean/Meta/Native.lean`. The report does not check native execution,
tactic code or the elaborator.

## Checking example programs

`--programs` compares the compiled bodies of the expression, function and
program definitions in the example files and the two sequential read
orders. At this revision there are 69 such definitions in SimuLang,
19 in Stacked Borrows and 28 in Tree Borrows. One more definition,
`sizeof_scalar`, supplies a size used by Tree Borrows. This gives 117
bodies. The selection excludes the logical predicates called `val_rel`.

The query keeps the order of arguments, references to other declarations,
lambda and let binding structure, and de Bruijn indices. It maps
Simuliris names through the compiled aliases and compares object-language
names byte for byte. It translates numeric literals, booleans, binders,
pairs, lists and finite map insertions to common forms. With `--show`
it prints both normalized trees for the selected name. A missing body or
unsupported term stops the query. A difference names the affected program.

The comparison ignores binder types, casts, universe parameters and the
type and instance arguments of the translated data constructors. It
compares references to other definitions by name without unfolding them.
It cannot establish semantic equivalence of the two object languages.

The report is a review aid. Shared references cannot establish equality
of the statements or arguments, the order of the proof steps, the
invariants chosen or the use made of an intermediate fact. Read both
proofs and run the [verification checks](../README.md#verification).

## Local Rocq setup

Skip this section for a Lean-only build. The following recipe uses a
separate opam root so it leaves your default switch and shell configuration
alone. It was tested on Linux with opam 2.6.1, Bubblewrap (`bwrap`), Git,
GNU Make, a C toolchain, `pkg-config` and GMP development headers.
Building OCaml in the switch keeps the compiler and its libraries together.
The Iris package index is pinned because the upstream build needs specific
development versions of Iris and std++.

Run once from the Lean package directory. The subshell asks opam to
leave installation of system packages to you.

```sh
(
  set -eu
  unset OPAMSWITCH
  export OPAMROOT="$PWD/.lake/review-opam"
  export OPAMASSUMEDEPEXTS=1
  opam init --bare --no-setup --no-opamrc
  opam switch create --no-switch review ocaml-base-compiler.5.4.0
  opam repository add --switch=review coq-released https://coq.inria.fr/opam/released
  opam repository add --switch=review iris-dev \
    'git+https://gitlab.mpi-sws.org/iris/opam.git#8e7da9e5656d234e0376e558df6769dc8b1f7514'
  opam install --switch=review ocamlfind.1.9.8 rocq-core.9.3.0 rocq-stdlib.9.2.0 \
    rocq-equations.1.3.2+9.3 rocq-elpi.3.8.0 \
    rocq-stdpp.dev.2026-11-27.2.4bfcd9aa rocq-iris.dev.2026-11-30.0.308f469e
  src="$PWD/.lake/simuliris-rocq"
  git clone --no-checkout https://gitlab.mpi-sws.org/iris/simuliris.git "$src"
  git -C "$src" checkout --detach 669e5f660909ab8e676708bc67cdea4c8d5d1ce9
)
```

For each review session, start a shell in that switch, follow
[Running the report](#running-the-report) and use `exit` to return.

```sh
opam exec --root="$PWD/.lake/review-opam" --switch=review --set-root --set-switch -- sh
```
