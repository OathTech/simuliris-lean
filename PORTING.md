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

One file complete. The next file is `simulation/language.v`, beginning
with `thread_id`. No simulation or adequacy result is claimed.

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

* **Iris-Lean feature (4), lines 8–133.** At dd3afcc7,
  `Iris/BI/BI.lean` uses `local stepindex Nat`. `Satisfiable`, its rules
  and the concrete `UPred` instance therefore support natural step
  indices. The upstream BI instances over other step-index types are
  outside this specialization. The resource type remains arbitrary.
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
  the unit frame from the updated validity witness.
