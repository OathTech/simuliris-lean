/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/primitive_laws.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimHeap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.StackedBorrows.ClassInstances
public import Simuliris.StackedBorrows.Tactics
public import Simuliris.StackedBorrows.Notation
public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.LogicalState
public import Simuliris.StackedBorrows.StepsRefl
public import Simuliris.StackedBorrows.StepsOpt

/-! Re-export the primitive simulation and reduction rules. -/
