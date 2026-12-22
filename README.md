# Simuliris for Lean

This directory is reserved for a structurally faithful Lean port of the
[Simuliris Rocq development](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9).
The [upstream file list](https://gitlab.mpi-sws.org/iris/simuliris/-/blob/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/_RocqProject)
and source at the pinned revision define the module structure, interfaces,
internal definitions and proof decomposition. API compatibility and
agreement on examples alone do not establish correspondence.

The package currently contains **only Lake scaffolding**. No upstream
declarations have been ported. The root module is empty. The package
has no compiler dependency.

From this directory, `lake build` checks the package setup on Lean 4.36.0.
As modules are ported, include them in the default build and inspect the
axioms of the translated theorems. Use `lake check` for isolated kernel
replay. Report source correspondence separately from Lean verification.
