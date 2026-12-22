# Simuliris port review

Reviewed 2026-12-22 from `251b786` against
[Simuliris 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/theories)
with Iris-Lean `dd3afcc7`. I found no missing premise in the adequacy
results I examined. The comparison and replay checks below do not
establish equivalence of the two developments.

## 1. Mixed-type heap metadata

At a fixed location and namespace, Rocq proves that metadata for
`true` equals metadata for natural zero. The initial port instead
proved this for `false`. [The sealed definition](../Simuliris/BaseLogic/GenSimHeap.lean#L114-L127)
stores a positive code, as at `base_logic/gen_sim_heap.v:69–74`.
Unsealing exposes the code, so same-type injectivity alone cannot
establish the mixed-type equalities.

The [scoped encoders](../Simuliris/Std/Countable.lean) now give the
Rocq results. Use `open Simuliris` or `open scoped Simuliris`. This
also selects the string code for `Ident`. Because `Ident` abbreviates
`List UInt8`, select `Pos.instCountableList` explicitly to encode a
list of ASCII characters. Local client encoders still take precedence.
The global Iris-Lean instances are unchanged.

| Payload | Initial Lean | Rocq and repaired Lean |
| --- | ---: | ---: |
| `true`, `false` | 2, 1 | 1, 2 |
| signed 1, −1 | 3, 2 | 2, 3 |
| `none`, `some 0` over naturals | 2, 3 | 1, 2 |
| pair of natural zeros | 26 | 3 |
| identifier consisting of one zero byte | 6 | 256 |

[Metadata.v](Metadata.v) and [Metadata.lean](Metadata.lean) also check
nested encodings and a map with keys 0 and 1. Its code is 25520 because
stdpp visits key 1 first. The Lean file allocates a heap and proves that
the `true` assertion equals the natural-zero assertion while `false` differs.
The default [heap tests](../SimulirisTest/BaseLogic/GenSimHeap.lean)
check the equalities through the public unsealing law.

## 2. Tactic extension points (medium)

**Should custom tactics have the same hooks as at the pin?** The
ordinary tactic forms work in the translated examples. Two extension
interfaces are narrower.

* At `simulang/proofmode.v:758–829`, the three `*_apply_core` tactics
  take success and retry callbacks. The [Lean cores](../Simuliris/SimuLang/Proofmode.lean#L944-L1000)
  take a lemma and a Boolean. The Rocq client steps through an `if`
  on failure, then invokes the supplied continuation. A Lean client
  cannot supply that policy through the corresponding core.
* At `stacked_borrows/proofmode.v:473–493` and
  `tree_borrows/early_proofmode.v:486–506`, `sim_bind_base` accepts
  a rule term and applies it positionally. [Stacked Borrows](../Simuliris/StackedBorrows/Proofmode.lean#L632-L651)
  and [Tree Borrows](../Simuliris/TreeBorrows/EarlyProofmode.lean#L668-L687)
  resolve a global identifier and match binder names. Passing the
  standard rule via a local binding fails. Renaming only `Kₜ` also
  prevents a global rule from applying.

**Recommendation.** Restore the two callbacks, keeping the ordinary
and smart forms as wrappers. For both borrow models, elaborate a rule
term, check its arguments by position and keep the existing checks on
the conclusion and side goals. Test backtracking, local and partially
applied rules and failure with an ill-typed rule.

## 3. Competing instances

Rocq and Lean now both select either of two orders on one carrier
and either of two heap bijections with the same key types.
[The lattice class](../Simuliris/Playground/Fixpoints.lean#L26-L64) and
[the bijection classes](../Simuliris/BaseLogic/GenHeapBij.lean#L24-L100)
previously treated known inputs as outputs, so a second instance could
hide the intended one. Ordinary search now honors those inputs. Separate
defaults handle an omitted order or missing value types.

[The Lean clients](Clients.lean) also distinguish heaps with identical
types by supplying `g`. The [default heap tests](../SimulirisTest/BaseLogic/GenHeapBij.lean)
reject a request combining types from incompatible instances.
When applying a pointwise bound to further arguments, Lean needs time
to choose an omitted order. Supply `leq` or use `have h := meet_left x y`
before applying `h` to the points.

## Corrections already made

* [SimuLang syntax](../SimulirisTest/SimuLang/Notation.lean) now
  gives `~ #true && #false` the pin's two-step result `#true`.
  It previously returned `#false`. The printer retains parentheses
  around a conditional or binding followed by an operator.
* [Read-only cells](../SimulirisTest/SimuLang/NaInv/ReadonlyRefl.lean)
  have the fraction as the outer second projection. All three
  `locInfinite` instances choose the default block and a fresh offset.
  Allocation still uses a fresh block.
* Qualified access was restored for 36 declarations. Other changes
  cover the range of `pool_safe_implies_app`, instance selection,
  tactic scope, closure checks and named operations. The porting guide
  records the corrections to two upstream tactic patterns.

## Reproducing the review

Use the [comparison environment](README.md#running-the-report) and the
built pinned checkout at `$src`. From the Lean package directory run

```sh
(
  set -eu
  lake build
  lake check
  lake env leanchecker --fresh SimulirisTest
  python3 review/compare.py "$src" --programs --extra --trust
  for name in Metadata Clients; do
    rocq compile -q -Q "$src/theories" simuliris -o ".lake/$name.vo" "review/$name.v"
    lake env lean "review/$name.lean"
  done
)
```

[Clients.v](Clients.v) and [Clients.lean](Clients.lean) exercise the last
two findings. The Lean file prints the three core types and checks that
the narrower calls fail while the controls succeed. These witnesses are
optional and stay outside the library.

The report pairs 5,295 declarations across 171 modules. It matched
all 117 selected program bodies and all 8,917 upstream lemma references
in proofs. [The report](README.md#additional-lemma-references) explains
the 73 additional Lean references. Read the
[porting guide](../PORTING.md#reading-rocq-names) for private imports
and the [safety instances](../PORTING.md#simulangclass_instancesv)
for the explicit order hypothesis needed outside proof mode.
