# Simuliris for Lean

> [!WARNING]
> **Early alpha.** AI agents built this Lean port, including its proofs,
> tests and documentation. Expect breaking changes. Lean's kernel checks
> proofs against the statements written here. Definitions and assumptions
> can still differ from the Rocq originals. Before relying on a result,
> compare its statement and definitions with upstream and review the
> [known differences](PORTING.md).

[Simuliris](https://iris-project.org/pdfs/2022-popl-simuliris.pdf) is a
separation logic for proving that optimizations of concurrent programs
preserve observable behavior. This independent Lean 4 port includes the
language-generic simulation and adequacy proofs, two program logics for
SimuLang, and examples for Stacked Borrows and Tree Borrows.

All 171 files in the [Rocq build at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/_RocqProject)
have Lean counterparts. The [paper index](PAPERS.md) connects published
results to Lean declarations. The [correspondence guide](PORTING.md)
maps files and records differences, including the specialization of some
interfaces to Iris-Lean's natural-number step indices. The
[review brief](review/DISCUSSION.md) covers mixed-type heap metadata,
tactic extension points and instance inference. The [backlog](BACKLOG.md)
lists open issues and how to check a proposed fix.

## Build and check

With Git and [Elan](https://github.com/leanprover/elan) on your path,
build from source in the repository root.

```sh
lake --no-cache build
```

Elan selects [Lean 4.36.0](lean-toolchain). The first build needs network
access to fetch the dependencies in [lake-manifest.json](lake-manifest.json).
The Iris-Lean revision has no release tag. Without `--no-cache`, Lake
first looks for a GitHub release, warns when it cannot find one, then
builds from source. Subsequent builds can use `lake build`.

Both the library and the `SimulirisTest` clients build by default.
Use `lake test` to build just the client target and its dependencies.
Rocq is only needed for the optional [source comparison](review/README.md).

For isolated kernel replay on Linux, install Bubblewrap (`bwrap`) and run
`lake check`. The host must allow Bubblewrap to create its sandbox.
See [verification](#verification) for coverage and diagnostics.

## Try a proof

In [§2.1 of the Simuliris paper](PAPERS.md#simuliris), the source
allocates a cell with value 42 and immediately reads it. The target keeps
the allocation and returns 42 directly. Save this as `Example.lean` and
run `lake env lean Example.lean` after building.

```lean
import Simuliris.SimuLang.SimpleInv.Examples.Paper
open Simuliris.SimuLang Simuliris.SimuLang.SimpLang
open Simuliris.SimuLang.SimpleInv.Examples.Paper

example : CtxRef sl(let: y := ref #42 in #42) sl(let: y := ref #42 in !y) :=
  ex_2_1_ctx

#print axioms ex_2_1_ctx
```

[`CtxRef`](Simuliris/SimuLang/Behavior.lean) takes the target first.
It lets a caller make this replacement in a well-formed context when
the surrounding functions and free variables meet its premises. The
[proof](Simuliris/SimuLang/SimpleInv/Examples/Paper.lean) uses
`ex_2_1_log` and adequacy. A [client](SimulirisTest/SimuLang/SimpleInv/Examples/Paper.lean)
uses the result to replace just the second of two reads under a fork.

## Using the library

If you use 0.0.1, see the [0.0.2 release notes](releases/v0.0.2.md) for
breaking changes and upgrade instructions.

Add this dependency to the `lakefile.toml` of a Lean 4.36.0 project.

```toml
[[require]]
name = "simuliris"
git = "https://github.com/OathTech/simuliris-lean"
rev = "main"
```

For a sibling checkout, replace the `git` and `rev` lines with
`path = "../simuliris-lean"`. Run `lake update simuliris` in the client
project. For a Git dependency, keep the client's `lake-manifest.json`
to reproduce the resolved revision or replace `main` with a specific commit.

Add `import Simuliris` or an individual module import to a file in your
client's build targets, then run `lake --no-cache build`. Lake builds the
modules your client imports. To try the whole library in a standalone
file, run `lake --no-cache build Simuliris` before `lake env lean File.lean`.

The port pins
[Iris-Lean at dd3afcc7](https://github.com/leanprover-community/iris-lean/tree/dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa/Iris)
for the [generalization of OFEs over step indices](https://github.com/leanprover-community/iris-lean/commit/354ee07b3b47fc2c3fbf4e5f07887e10456fceae)
used in [the language interface](Simuliris/Simulation/Language.lean).
The Iris-Lean tags `v4.36.0` and `v4.36.0-cached` predate that change.

### Composing refinements

Use `prog_ref_trans` to [compose whole-program refinements](SimulirisTest/Behavior.lean).
Here `hi` proves that related initial states are equal, and `ho` proves
transitivity of the observation relation.

```lean
import Simuliris.Simulation.Behavior
open Simuliris

example {Λ : Language} (I : Λ.state → Λ.state → Prop) (main : Ident)
    (u : Λ.val) (O : Λ.val → Λ.val → Prop)
    (hi : ∀ t s, I t s → t = s) (ho : ∀ a b c, O a b → O b c → O a c)
    (p₁ p₂ p₃ : Prog Λ) (h₁ : ProgRef I main u O p₁ p₂)
    (h₂ : ProgRef I main u O p₂ p₃) : ProgRef I main u O p₁ p₃ :=
  prog_ref_trans I main u O hi ho p₁ p₂ p₃ h₁ h₂
```

### SimuLang contexts

For a selected occurrence, use a list of general context items ordered
from the hole outwards. See [the well-formedness test](SimulirisTest/SimuLang/Wf.lean)
for the proof that an edit preserves the head predicate.

```lean
import Simuliris.SimuLang.Wf
open Simuliris.SimuLang.SimpLang

example (e e' : Expr) :
    fillCtx [.pairR e, .fork] e = .fork (.pair e e) ∧
    fillCtx [.pairR e, .fork] e' = .fork (.pair e e') := ⟨rfl, rfl⟩
```

For the SimuLang instance, open `Simuliris.SimuLang` and
`Simuliris.SimuLang.SimpLang`. Write `sl(let: x := #1 in x + #2)` for
an expression or `sv((#1, #true))` for a value. A splice such as `&body`
inserts a Lean term. Bare identifiers inside the quotation name object
variables. The [notation tests](SimulirisTest/SimuLang/Notation.lean)
give examples with both memory orders.

The [caller composition test](SimulirisTest/SimuLang/Behavior.lean)
applies two `CtxRef` hypotheses at one context, function name, argument
and program table. The caller supplies evidence that the intermediate
body closes under the same argument. Only then can
`Simuliris.SimuLang.prog_ref_trans` chain the whole-program results.

### Adequacy and optimization examples

For generic adequacy, start with
[`slsls_adequacy`](Simuliris/Simulation/Adequacy.lean). The caller
chooses the simulation parameters after learning the two initial
states. Given related starts and a safe source, the result proves
target safety, matches main-thread returns and transfers fair
target divergence to the source. The [SimuLang client](SimulirisTest/Adequacy.lean)
shows how to use the theorem at `isat` with a setup premise for each
initial globals map.

The [two-invariant client](SimulirisTest/SimuLang/NaInv/Examples/Paper.lean)
combines two of the paper's optimizations. `composeLoads` first applies
`ex_2_1_ctx` to the expression between a store and a load. It proves
`GenExprWf ReadonlyWf` for the resulting expression, then applies
`load_na_ctx` to remove the last load. The intermediate function is
the same on both sides of the use of `prog_ref_trans`.

For Stacked Borrows, open `Simuliris.StackedBorrows` and
`Simuliris.StackedBorrows.BorLang`. The [loop proof](Simuliris/StackedBorrows/Examples/Coinductive.lean)
moves a shared-reference read out of a loop. It keeps the deferred
read in the invariant and resolves it on each iteration. The
[caller](SimulirisTest/StackedBorrows/Examples/Coinductive.lean)
checks the variable binding and applies `sim_loop_ctx` at `main`.

For Tree Borrows, open `Simuliris.TreeBorrows` and
`Simuliris.TreeBorrows.BorLang`. The [unprotected loop proof](Simuliris/TreeBorrows/Examples/Unprotected/SharedDeleteReadEscapedCoinductive.lean)
uses the first paired read to justify later source-only reads across
calls. The [adjacent read swap](Simuliris/TreeBorrows/ReadReadReorder/ReadReorder.lean)
is a separate sequential result. It proves equality of the reachable
expressions and states after four nonforking steps for distinct binding
names, even when the two reads overlap.

In either borrow model, use `open scoped SimProof` to enable its tactics.
After `log_rel`, introduce the target result, source result and relation
for each free variable in ascending identifier order. The
[activated write example](Simuliris/TreeBorrows/Examples/Protected/MutableReorderWriteUpActivatedPaper.lean)
shows the corresponding `iintro` pattern.

## Verification

The correctness checks are a successful build, inspection of
`#print axioms` on the headline results in `SimulirisTest/` (only
`propext`, `Classical.choice` and `Quot.sound` are standard) and isolated
kernel replay with `lake check`. The build prints the axiom reports.
To inspect a single file, run `lake env lean SimulirisTest/Adequacy.lean`.
The checker rejects nonstandard axioms in the export. Replay with the
sandbox disabled is a diagnostic only.

Lean 4.36 starts replay at noninternal names and follows their
dependencies. The test modules expose eight client proofs for this
purpose. Five cover adequacy, caller composition, a load optimization
using both SimuLang invariants, a loop and a read swap. Three
[negative examples](SimulirisTest/SimuLang/Behavior.lean) check the
refinement conditions separately. For a `main` whose body is the
constant `1`, they rule out returning `0`, deleting `main` and replacing
it with a fair infinite loop. Private regression tests are checked at
build time.
For an additional diagnostic,
`lake env leanchecker --fresh SimulirisTest` replays the imported
environment including private declarations. The single-module
form `lake env leanchecker SimulirisTest.SimuLang.Notation`
checks that module against its imports. Neither command enforces
an axiom allowlist.

To inspect axioms and runtime annotations for the library and test
theorems, including private proofs, run the [Lean-only report](review/README.md#inspecting-lean-dependencies).

```sh
SIMULIRIS_REVIEW_ALL_PROOFS=1 lake env lean review/Trust.lean
```

For source review, the optional [comparison tool](review/README.md)
pairs declarations, compares imports, declaration order and opacity, and lists
lemma references in both compiled proofs. Its `--programs` option
compares the syntax of the compiled example programs. These comparisons
do not prove equivalence of the Rocq and Lean developments. To inspect
axioms and runtime annotations across all paired declarations, use
[`--trust`](review/README.md#inspecting-lean-dependencies).

## Credits and licenses

This port uses the [BSD 3-Clause license](LICENSE) of
[upstream Simuliris](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9).
Source headers identify code adapted from other projects.

* Adaptations from [Iris](third_party/iris/LICENSE) and
  [std++](third_party/stdpp/LICENSE) also use BSD 3-Clause. The upstream
  Iris license excludes its `docs/` and `tex/` directories.
* Adaptations from Iris-Lean, including notation, tactics and proof rules,
  retain their [Apache 2.0 license](third_party/iris-lean/LICENSE). The
  [notice](third_party/iris-lean/NOTICE) refers to the Iris-Lean
  [`copyright-notices` tag](https://github.com/leanprover-community/iris-lean/tree/copyright-notices).
