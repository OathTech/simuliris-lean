/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/primitive_laws.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimHeap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.StepsAll

/-! Re-export the primitive simulation and reduction rules. -/
