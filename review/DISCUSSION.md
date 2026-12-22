# Simuliris port review

Reviewed 2026-12-22 from `251b786` against
[Simuliris 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/theories)
with Iris-Lean `dd3afcc7`. The most important open discrepancy is an
observable difference in the generic heap interface. The other two
decisions concern clients that extend tactics or use multiple instances.
I found no missing premise in the adequacy results I examined. The
comparison and replay checks below do not establish equivalence of the
two developments.

## 1. Mixed-type heap metadata (high)

**Which encodings should a Simuliris client be able to rely on?**
At a fixed location and namespace, Rocq proves that metadata for
`true` equals metadata for natural zero. Lean proves this for `false`.
[The Lean witness](Metadata.lean) allocates a heap, sets the metadata
to `true` and proves that the Rocq equality is false for that heap.
[The Rocq witness](Metadata.v) proves the equality for every named heap.

[`metaAtDef`](../Simuliris/BaseLogic/GenSimHeap.lean#L114-L127) stores
a positive code, as at `base_logic/gen_sim_heap.v:69–74`. The
unsealing law makes the code observable. Here are the codes checked
by the two witnesses.

| Payload | Rocq | Lean |
| --- | ---: | ---: |
| `true`, `false` | 1, 2 | 2, 1 |
| signed 1, −1 | 2, 3 | 3, 2 |
| `none`, `some 0` over naturals | 1, 2 | 2, 3 |
| pair of natural zeros | 3 | 26 |
| identifier consisting of one zero byte | 256 | 6 |

Within one type and encoding, injectivity still gives `metaAt_agree`.
I found no downstream Simuliris proof using the cross-type equality.
The difference affects clients of the generic interface.

**Recommendation.** Supply scoped stdpp-compatible encoders for the
standard Simuliris payloads. Keep explicit client encoders and leave
Iris-Lean's global instances alone. Test composed encodings and the
allocated-heap witness. [A local Boolean instance](Metadata.lean#L41-L64)
restores both pinned Boolean lemmas and leaves the other rows open.
Limiting the contract to same-type agreement would explicitly
narrow what clients can recover by unsealing.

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

## 3. Competing instances (medium)

**Should clients have to name the intended instance?** Rocq selects
either of two orders on one carrier and either of two heap bijections
with the same key types. In Lean, [`Lattice`](../Simuliris/Playground/Fixpoints.lean#L26)
marks the order as an output. The [heap bijection classes](../Simuliris/BaseLogic/GenHeapBij.lean#L24-L38)
do the same for the value types and heap evidence. Search can fail
even when the caller specifies the order or value types. Both
dictionaries remain usable explicitly.

**Recommendation.** Keep the explicit forms `@top_upper_bound L r _ lr x`
and `genHeapBijInv (g := g₁) (hb := hb₁) R` available. Test a separate
inference rule for the common single-instance case before changing
the classes. A direct switch to `semiOutParam` broke existing fixed-point
and location-only uses in trial builds.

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
