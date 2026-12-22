/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/simulation.v at 669e5f6.
-/
module

public import Iris.BI
public import Simuliris.Simulation.Language

/-! Separate notation classes for value and expression postconditions. The
postcondition comes first, followed by the thread, target and source. -/

@[expose] public section

namespace Simuliris
open Iris

@[rocq_alias simuliris.simulation.simulation.Sim]
class Sim (PROP : Type _) [BI PROP] (Λ : Language) where
  sim : (Λ.val → Λ.val → PROP) → ThreadId → Λ.expr → Λ.expr → PROP

attribute [rocq_alias simuliris.simulation.simulation.sim] Sim.sim
export Sim (sim)

@[rocq_alias simuliris.simulation.simulation.SimE]
class SimE (PROP : Type _) [BI PROP] (Λ : Language) where
  simExpr : (Λ.expr → Λ.expr → PROP) → ThreadId → Λ.expr → Λ.expr → PROP

attribute [rocq_alias simuliris.simulation.simulation.sim_expr] SimE.simExpr
export SimE (simExpr)

scoped syntax:45 term:46 " ⪯{" term "} " term:max " {" noWs "{ " term " }" noWs "}" : term
scoped syntax:45 term:46 " ⪯{" term "} " term:max " [" noWs "{ " term " }" noWs "]" : term

scoped macro_rules
  | `($et ⪯{ $π } $es {{ $Φ }}) => `(sim iprop($Φ) $π $et $es)
  | `($et ⪯{ $π } $es [{ $Φ }]) => `(simExpr iprop($Φ) $π $et $es)

end Simuliris
