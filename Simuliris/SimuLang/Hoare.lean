/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/hoare.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.SimpleInv.Inv

/-! Hoare triples for simulation and one-sided reductions. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Iris Iris.BI

section FixBI
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.hoare.hoareSim]
def hoareSim (P : IProp GF) (eₜ eₛ : Expr) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    IProp GF := iprop(□ (P -∗ simExpr (Λ := simpLang) Φ π eₜ eₛ))

@[rocq_alias simuliris.simulang.hoare.hoareTgt]
def hoareTgt (P : IProp GF) (eₜ : Expr) (Ψ : Expr → IProp GF) : IProp GF :=
  iprop(□ (P -∗ targetRed (Λ := simpLang) eₜ Ψ))

@[rocq_alias simuliris.simulang.hoare.hoareSrc]
def hoareSrc (P : IProp GF) (eₛ : Expr) (π : ThreadId) (Ψ : Expr → IProp GF) : IProp GF :=
  iprop(□ (P -∗ sourceRed (Λ := simpLang) eₛ π Ψ))

end FixBI

scoped syntax:50 "{{{ " term " }}} " term:51 " ⪯[" term "] " term:max " {{{ " term " }}}" : term
scoped syntax:45 "[{{ " term " }}] " term:max " [{{ " term " }}]t" : term
scoped syntax:45 "[{{ " term " }}] " term:max " @ " term:max " [{{ " term " }}]s" : term

scoped macro_rules
  | `({{{ $P }}} $t ⪯[ $π ] $s {{{ $Φ }}}) => `(hoareSim iprop($P) $t $s $π iprop($Φ))
  | `([{{ $P }}] $t [{{ $Ψ }}]t) => `(hoareTgt iprop($P) $t iprop($Ψ))
  | `([{{ $P }}] $s @ $π [{{ $Ψ }}]s) => `(hoareSrc iprop($P) $s $π iprop($Ψ))

end Simuliris.SimuLang
