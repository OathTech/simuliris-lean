# Simuliris for Lean

This is an independent Lean port of [Simuliris at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9).
The goal is to preserve the definitions, interfaces and proof structure of
all 171 files in the [source inventory](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/_RocqProject).
The project is in progress. See [correspondence and coverage](PORTING.md)
for completed modules, differences and the next gap.

## Using the library

Run the following commands from this directory with Elan available.

```sh
lake build
lake check
```

The toolchain is Lean 4.36.0. The manifest pins
[Iris-Lean at dd3afcc7](https://github.com/leanprover-community/iris-lean/tree/dd3afcc7bf8f47737f92249b08ecbc0cf254c9aa/Iris)
and its dependencies. Use `lake --no-cache build` for a source build.
The default targets include the library and the `SimulirisTest` client
checks. To use the library, `import Simuliris` or import the individual
module, then `open Simuliris`.

The correctness checks are a successful build, inspection of
`#print axioms` on the headline results in `SimulirisTest/` (only
`propext`, `Classical.choice` and `Quot.sound` are standard) and isolated
kernel replay with `lake check`. Replay with the sandbox disabled is
a diagnostic only. Source correspondence requires separate review.

Upstream copyright and redistribution terms are in [LICENSE](LICENSE).
The stdpp correspondence lemmas carry the [std++ terms](LICENSE.stdpp).
