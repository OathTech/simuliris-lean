# Follow-up work

## Use Iris's standard solver for memory-order constraints

At Iris-Lean `dd3afcc7`, replacing [`TCFastDone`](Simuliris/Std/TCFastDone.lean)
with `Iris.ProofMode.TCSideCondition` leaves an obligation on a load
with unknown order and misses the reversed store hypothesis
`Order.na2 ≠ o`. A load without order evidence needs the weaker,
state-independent fact.

To retry, use `TCSideCondition` in the [load and store instances](Simuliris/SimuLang/ClassInstances.lean)
and [clients](SimulirisTest/SimuLang/ClassInstances.lean), use its
`sidecondition` projection, and run
`lake --no-cache build SimulirisTest.SimuLang.ClassInstances`.
Remove the local solver when both inequality directions work, search
falls back cleanly without evidence, and a caller's unknown order stays
unassigned.

## Generalize the remaining natural-number step indices

The pinned Iris-Lean BI and its Csum, Excl, Agree, Heap and View algebras
fix the step index to `Nat`. The [correspondence guide](PORTING.md)
marks the affected interfaces as exception 4.

When Iris generalizes those dependencies, check that a client with an
arbitrary `[SIdx SI]` can instantiate `Sim` and `SimE`, both SimuLang
paired-list lemmas and both borrow tag-map views. Keep the existing
natural-number clients working and rerun the [verification checks](README.md#verification).
