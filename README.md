# Simuliris for Lean

This is an independent Lean port of [Simuliris at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9).
All 171 files in the [source inventory](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/_RocqProject)
have Lean counterparts. The [paper index](PAPERS.md) links the Simuliris
and Tree Borrows results to their Lean proofs. The [correspondence guide](PORTING.md) maps
source files to modules, follows the proof arguments and records the
differences. In particular, Iris-Lean's BI uses natural step indices.
The affected simulation interfaces specialize to that case.
The [review brief](review/DISCUSSION.md) describes open differences
in mixed-type heap metadata, tactic extension points and instance inference.

## Using the library

Run the following commands from this directory with Elan available.

```sh
lake build
lake check
```

The toolchain is Lean 4.36.0. The manifest pins
[Iris-Lean at dd3afcc7](https://github.com/leanprover-community/iris-lean/tree/dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa/Iris)
and its dependencies. This revision includes the
[generalization of OFEs over step indices](https://github.com/leanprover-community/iris-lean/commit/354ee07b3b47fc2c3fbf4e5f07887e10456fceae)
needed by [the language interface](Simuliris/Simulation/Language.lean)
and still targets Lean 4.36.0. Use `lake --no-cache build` for a source
build. The default targets include the library and the `SimulirisTest`
client checks.

To use a sibling checkout from a Lean 4.36.0 client, add this dependency
to the client’s `lakefile.toml` and adjust `path` to the directory that
contains this README.

```toml
[[require]]
name = "simuliris"
path = "../simuliris"
```

Use `import Simuliris` or import the individual module, then
`open Simuliris`. Run `lake build` from the client directory.

The first four modules support composition of whole-program refinements.
For a checked client see [the composition test](SimulirisTest/Behavior.lean).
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

## Verification

The correctness checks are a successful build, inspection of
`#print axioms` on the headline results in `SimulirisTest/` (only
`propext`, `Classical.choice` and `Quot.sound` are standard) and isolated
kernel replay with `lake check`. Replay with the sandbox disabled is
a diagnostic only.

Lean 4.36 starts replay at noninternal names and follows their
dependencies. The test modules expose five client proofs for this
purpose, covering adequacy, caller composition, the two invariant
proofs, a looping program and the read swap. Private regression
tests are checked at build time. For an additional diagnostic,
`lake env leanchecker --fresh SimulirisTest` replays the imported
environment including private declarations. The single-module
form `lake env leanchecker SimulirisTest.SimuLang.Notation`
checks that module against its imports. Neither command enforces
an axiom allowlist.

For source review, the optional [comparison tool](review/README.md)
pairs declarations, compares imports, declaration order and opacity, and lists
lemma references in both compiled proofs. Its `--programs` option
compares the syntax of the compiled example programs. To inspect
axioms and runtime annotations across all paired declarations, use
[`--trust`](review/README.md#inspecting-lean-dependencies).

Upstream copyright and redistribution terms are in [LICENSE](LICENSE).
The stdpp correspondence lemmas carry the [std++ terms](LICENSE.stdpp).
For notation support adapted from Iris-Lean, see its
[license](LICENSE.iris-lean) and [notice](NOTICE.iris-lean).
