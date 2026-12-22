# Source correspondence

Paths and line numbers refer to
[theories at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/theories).
Each Lean file under `Simuliris/` follows its source file in order.
Search for the qualified `rocq_alias` to locate a declaration. The aliases
include the package and file path to distinguish repeated local names.
Review the stated assumptions, proof steps and consumer as well as the
alias. The test modules contain usage checks, separate from port coverage.

## Coverage

| Rocq file | Lean module under Simuliris | Last declaration |
| --- | --- | --- |
| logic/satisfiable.v | Logic.Satisfiable | isat_later_false |
| simulation/language.v | Simulation.Language | thread_id_equiv |
| simulation/fairness.v | Simulation.Fairness | fair_div_traditional_coind |
| simulation/behavior.v | Simulation.Behavior | prog_ref_trans |
| simulang/base.v | SimuLang.Base | big_sepL2_to_sepL_r |
| simulang/locations.v | SimuLang.Locations | Loc_add |
| simulang/lang.v | SimuLang.Lang | simp_lang |
| simulang/wf.v | SimuLang.Wf | expr_gen_ctx_wf_fill |
| simulation/simulation.v | Simulation.Simulation | SimE |

Nine files complete. SimuLang contexts can select a repeated occurrence
and reconstruct an expression. The next file is `simulation/slsls.v`,
beginning with `simulirisGS`. The simulation construction and adequacy remain open.

## logic/satisfiable.v

* Lines 5–18 define the four fields of `Satisfiable`. The class needs
  `BI` and `BIUpdate`. The derived rules and framed instance retain
  `BIAffine` as in the checked Rocq types. `satFrame` itself needs only
  the BI and external predicate.
* Lines 20–73 use monotonicity, including both directions in `sat_equiv`.
  `sat_or` uses the Boolean existential as in `or_alt`. The implication
  and wand proofs use the two distinct elimination rules.
* Lines 75–102 give the framed predicate and instance. The latter moves
  the frame under update and existential before using the original
  instance. Compare `simulation/adequacy.v:47–53,331–343` with
  `SimulirisTest/Satisfiable.lean`. These tests exercise the same order
  of elimination and instance selection without assuming a simulation.
* Lines 106–133 instantiate the class with a zero-index witness.
  Update elimination uses the unit frame, introduction uses validity of
  the unit and the last lemma uses vacuity of later at zero.

### Encoding differences

Rocq's implicit step index in this file is already natural. In a Rocq
session importing `simuliris.logic.satisfiable`, use `Set Printing All.`
then `Check @Satisfiable.` and `Check @isat.` to expose
`stepindex_finite.natSI`. No step-index cases are lost here.

* **Lean idiom (2), lines 17, 27–33.** Lean class fields cannot quantify
  over universe levels. `Satisfiable.sat_exists` quantifies at the carrier
  universe. The public `sat_exists` theorem derives elimination at any
  universe by factoring through the image in the carrier, using the same
  witness in both directions. Lean has no Rocq setoid rewriting obligation
  to register. `sat_if` and `sat_equiv` give the two properness laws as
  theorems. Iris-Lean's `BI.equiv_iff` identifies equality with mutual
  entailment, used explicitly by `sat_equiv`.
* **Lean idiom (2), lines 108–121.** `UPred.holds` accepts `ValidAt M 0`,
  so `isat` packs the resource with its validity proof. `isat_iff` proves
  equivalence to the unpacked witness statement. `validN_op_left` discards
  the unit frame from the updated validity witness. The resource binder
  uses Iris-Lean's `UORA`, the interface of its `UPred` and `IResUR`.
  `UCMRA` extends it in `Iris/Algebra/CMRA.lean`, so the instance also
  specializes to the source's classical unital algebras.

## simulation/language.v

* Lines 4–243 separate the classification type, 14 mixin laws, bundled
  language and projections. The five carriers have independent universe
  parameters. The call rule is an equivalence. The value rule is the
  forward exclusion only. The primed forms of context laws still refer
  to classification before the corresponding value lemmas.
* Lines 244–498 keep `PrimStep` relational with two explicit fill
  equations. `base_redex_unique` factors the contexts by `step_by_val`,
  uses injectivity and excludes a value by `val_base_stuck`. The result
  retains composition with the empty context. No unit law for context
  composition is required. Compare `simulation/lifting.v:26–35` with the
  decomposition using `fill_reducible_prim_step` in the language tests.
* Lines 500–835 keep the pool split into prefix, scheduled thread and
  suffix. Children go last. `pool_step_iff` proves the indexed update
  characterization in both directions. The context lifting proof
  distinguishes scheduling the selected occurrence from a different one.
  Sub-pool steps may change the scheduled index.
* Lines 836–1030 lift no-fork prefixes to singleton and general pools.
  An empty prefix only gives trace inclusion. A following primitive
  step gives equality with the singleton trace set. The entry lookup
  test mirrors `simulation/adequacy.v:329` via `safe_call_in_prg`,
  `pool_safe_call_in_prg`, `fill_not_stuck` and `prim_step_call_inv`.
* Lines 1033–1143 retain safety as a premise of `SafeReach`, context
  closure of the postcondition and the two pool rules. Both discrete
  OFEs work at an arbitrary Iris-Lean step-index type.

### Encoding differences

All of these are Lean idioms (2).

* Lines 10–147 use `Ident` (a list of bytes) for arbitrary Rocq strings.
  `Ident.ofString` encodes text as UTF-8. Bytes outside UTF-8 remain
  representable. `GMap` and `GSet` in `Std/FiniteMap.lean` use Lean's
  extensional finite trees and Iris-Lean's lawful map and set instances.
  `GMap.ext`, `mem_dom` and `lookup_union` give extensionality, domain
  membership and the left-biased overlap rule. The distinct `∪ₘ`
  notation selects Iris map union explicitly.
* Lines 89–147, 199 and 322 use dependent record projections with Lean
  dot notation, structure literals for construction and
  `Function.Injective` theorems for `Inj (=) (=)`. The expression and
  value types select the notation through their language. `Option.isSome`
  is equivalent to the existential lookup by `Option.isSome_iff_exists`.
  Lean's `List.set` preserves length even outside the domain.
* Lines 787–859 use Batteries `List.Subperm` for stdpp `⊆+`.
  `Stdpp.submseteq_iff_subperm` in `Std/Subperm.lean` proves equivalence
  with the five stdpp rules. `List.Subperm.set` moves two matching
  occurrences to the front and cancels them as in `submseteq_insert`.
* Lines 1136–1143 give `exprO` and `threadIdO` as discrete OFE structures
  with instances on the original carriers. Iris-Lean uses equality for
  OFE equivalence. The instance on the natural-number abbreviation
  `ThreadId` is scoped to `Simuliris` to avoid changing unrelated clients.
  Tests check both distance relations definitionally.

## simulation/fairness.v

* Lines 16–193 keep executions as functions into left-associated triples,
  with `DivExec` bundling the initial-state and step proofs. Advancement,
  extension and trace extraction use the same indices. Active threads are
  defined by filtering indexed expressions. The proof from activity to
  enabledness requires pool safety.
* Lines 201–298 use well-founded induction on strict subsets of the
  initially active threads. The bound combines the chosen thread and
  remaining set by one plus their maximum. Coinduction uses the pair of
  fair divergence and safety as the invariant.
* Lines 305–472 distinguish single steps, finite traces, infinite steps
  and infinite nonempty traces with delays. `StepDecr` applies to every
  other entry in the original map. The proof of service for all active
  threads nests induction on a chosen delay inside strict subset induction.
* Lines 475–634 reconstruct delays backwards, resetting the scheduled
  entry to zero after incrementing the rest. Trace independence holds
  after filtering to active threads. `fair_div_coind_unfold` uses it to
  match the next round's chosen delays.
* Lines 639–776 construct an execution from the chosen successor.
  Induction on the initial delay bounds the wait. Advancing the execution
  to the point of continuous enabledness then gives fairness. The
  traditional-to-coinductive direction assumes safety. The converse and
  the coinductive-to-delay equivalence do not. Compare the conversions
  at `simulation/adequacy.v:223–227` with `SimulirisTest/Fairness.lean`.

### Encoding differences

* **Lean idiom (2), lines 19–75, 690–697.** Tuple projections on the
  abbreviation `ExecEntry` implement the pool, state and id notation.
  `CoeFun` projects the execution. Rocq program obligations are the
  `exec_diverges` fields of the corresponding structure literals.
* **Lean idiom (2), lines 201–206, 330–342.** Lean's `coinductive`
  predicates generate a `coinduct` rule. The invariant carries the
  arguments generalized by each Rocq `cofix`. Each recursive invocation
  supplies the next witness of that invariant, preserving the nonempty
  round or single-step premise.
* **Lean idiom (2), lines 586–593, 646–697.** The strong trace and step
  inversion use `Classical.indefiniteDescription` to return subtypes
  with the original witnesses. Definitions using this choice are
  `noncomputable`. The recursion on the requested time remains structural.
  Rocq's `Print Assumptions fair_div_traditional_coind.` reports classical
  logic and constructive indefinite description. Lean uses standard choice.

## simulation/behavior.v

* Lines 14–64 preserve target before source, the safe source premise,
  divergence, return and safety in order. The alternate judgment permits
  any target behavior when the source has undefined behavior.
* Lines 67–168 use induction on behaviors and pool steps. The classical
  cases in the equivalence proof are separate from `prog_ref_trans`.
* Lines 170–201 require initial related states to be equal. Reflexivity
  and transitivity each need only the corresponding observation law.
  The transitivity proof obtains intermediate safety from the second
  refinement before applying the first. It uses the matched intermediate
  return as input to the second return clause.
  `SimulirisTest/Behavior.lean` tests the shared initializer pattern used
  by `simulang/behavior.v:14–15,52–56` and the directions of safety and
  divergence.

**Lean idiom (2), lines 170–201.** The relation laws are given as their
universally quantified propositions. This keeps transitivity in `Prop`
while Lean's general `Trans` class is data in `Type`. The quantified
program and value arguments are available directly to clients.

## simulang/base.v and simulang/locations.v

* Both paired-list lemmas in `base.v:6–25` induct on the first list
  with the other list and predicate generalized. Witness collection
  inverts the empty and cons cases, extracts the head and tail witnesses
  separately and constructs their cons. Right projection retains the
  length premise. Compare `heapbij.v:215–216` with the witness and
  projection test in `SimulirisTest/SimuLang/Locations.lean`.
* `locations.v:6–71` keeps the dynamic/global block sum, signed index,
  countability through sums and products, both infinite instances,
  constructor tests, injections and offset laws. The tests exercise
  freshness and offsets together, used at `lang.v:704–724,1040–1050`.

### Encoding differences

* **Iris-Lean feature (4), base.v:6–25.** Both lemmas quantify over
  `SI : sidx` upstream. `Iris/BI/BI.lean` at dd3afcc7 fixes the BI
  to natural step indices. These two lemmas cannot instantiate another
  index type. Their list element types and BI carrier remain independent.
* **Lean idiom (2), locations.v:6–38.** `Pos.xH` is binary positive one.
  `Std/Countable.lean` supplies the missing countability instances
  for sums, products and bytes, with explicit decoding inverses.
  Extensional maps order keys by positive codes. `Pos.Countable.lawfulEqOrd`
  uses injectivity to show that this comparison recognizes exactly equal
  keys. The representation of codes is local to Lean.
* **Lean idiom (2), locations.v:31–38.** Iris-Lean's `InfiniteType`
  supplies an injective enumeration. `Std/Infinite.lean` extends it with
  stdpp's permutation-invariant fresh function, including the original
  partial inverse construction, maximum fold for positives and product
  embedding. `posBound_toNat` gives the maximum update law. `is_fresh`
  proves the finite set version used by allocation.

## simulang/lang.v and simulang/wf.v

* `lang.v:37–320` keeps the syntax, classifications, unboxed test, heap,
  initializer and instances inside `SimpLang`. The four discrete OFEs
  use natural indices already in Rocq (`Set Printing All. Check @stateO.`
  and similarly for `locO`, `valO` and `exprO`). The anonymous inhabited
  lock instance is the zero-reader state.
* Lines 323–590 distinguish 21 evaluation items from 29 general items.
  Right-to-left evaluation requires a value on the right before taking
  a left step. A while loop unrolls before the condition is evaluated.
  The head decompositions retain the order of every remaining child.
* Lines 592–828 preserve single substitution and the interpreter for
  primitive operations. Equality requires at least one unboxed operand.
  Quotient and remainder use truncation and reject zero divisors. Signed
  bit operations use `Iris.Std.BitOp`. The array proof inducts over cells,
  with singleton union on the left. Four interval lemmas precede the
  lookup characterization for freeing memory.
* Lines 830–1069 keep 24 base steps. `FreeN` requires the exact extent of
  a dynamic block even though the auxiliary `freeMem` operates on any
  range. Non-atomic accesses use both phases and retain the original
  reader counts or write lock. The proof of `fill_eq` removes the last
  item from both decompositions using non-value injectivity.
* Lines 1072–1307 preserve both orders of interaction with parallel
  substitution. Composition and the free variable result induct over
  fresh insertions. The mixin uses the preceding classification, filling
  and substitution lemmas. `simpLang` packages it as a `Language`.
* `wf.v:7–101` lifts an arbitrary head condition, including its own
  value case. Both filling proofs induct over the context, then split
  by item. Compare the outer item and sibling obligations at
  `log_rel_structural.v:43–77` with `SimulirisTest/SimuLang/Wf.lean`.
  That test also changes one of two identical subexpressions under
  a fork and uses the generic call rule on the packaged language.

### Encoding differences

* **Lean idiom (2), lang.v:25–28,93–96,624–626,842–844,1304–1307.**
  Open `Simuliris.SimuLang.SimpLang` for the concrete names and scoped
  sequence notation. `ofVal` abbreviates the constructor. Namespaces
  disambiguate the concrete and generic interfaces. The full expression
  and value parsers belong to `notation.v`.
* **Lean idiom (2), lang.v:217–315.** Decidable equality is derived.
  `Val.encodeTree` and `Val.decodeTree` expose the two recursive functions
  local to the countability proof in Rocq. The inverse is proved by
  induction with the same tags and default value. `Std/GenTree.lean`
  encodes a tree by a list of leaves and arity/tag pairs. Its mutual
  recursion is related to list flattening by `childrenToList_eq_flatMap`.
* **Lean idiom (2), lang.v:696–828,1072–1257.** The map operations are
  extensional. `GMap.partialMap_insert` proves equality of Iris's
  alter-based insertion and Lean's library insertion, allowing
  `GMap.inductionOn` to reuse Iris's finite-map induction. Binder deletion
  and insertion are in `Std/Binders.lean`. The qualified
  `freeVars.binderToCtx` is needed in the public definition of free
  variables. `binderDelete_eq` remains private.
* **Lean idiom (2), wf.v:52–101.** List `Forall` is expressed by
  universal quantification over members. The cons, append and singleton
  laws are Lean's `List.forall_mem_*` equivalences. The same head and
  sibling premises are recovered on each item.

## simulation/simulation.v

* Lines 9–29 expose two classes with the postcondition first, then the
  thread id, target and source. `Sim` uses a value postcondition and
  `SimE` uses an expression postcondition. The two notations reduce
  definitionally to the corresponding methods as checked in
  `SimulirisTest/Simulation.lean`. Compare the two instance bodies at
  `slsls.v:265–275`.
* **Lean idiom (2), lines 9–29.** Rocq's single-method classes are
  convertible to functions. Lean class projections `sim` and `simExpr`
  apply their fields. The scoped syntax uses Iris-Lean's postcondition
  delimiters, with compound right operands parenthesized as in `WP`.
  The commented-out binder syntax is absent upstream.
* **Iris-Lean feature (4), lines 9–15.** Both classes take a BI at
  arbitrary `SI` upstream. As with the paired-list lemmas the BI here
  fixes natural indices. The language remains independently polymorphic.
