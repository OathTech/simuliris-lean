module

import Simuliris.Simulation.Simulation

open Iris Iris.BI Simuliris

section
variable {PROP : Type _} [BI PROP] {Λ : Language} [Sim PROP Λ] [SimE PROP Λ]
local bi PROP

example (π : ThreadId) (eₜ eₛ : Λ.expr) (Φ : Λ.val → Λ.val → PROP) :
    (eₜ ⪯{π} eₛ {{ Φ }}) = sim (Λ := Λ) Φ π eₜ eₛ := rfl

example (π : ThreadId) (eₜ eₛ : Λ.expr) (Φ : Λ.expr → Λ.expr → PROP) :
    (eₜ ⪯{π} eₛ [{ Φ }]) = simExpr (Λ := Λ) Φ π eₜ eₛ := rfl

example (π : ThreadId) (eₜ eₛ : Λ.expr) (Φ : Λ.expr → Λ.expr → PROP) :
    eₜ ⪯{π} eₛ [{ Φ }] ⊢ eₜ ⪯{π} eₛ [{ fun x y => Φ x y }] := entails_refl

#print axioms Sim.sim
#print axioms SimE.simExpr

end
