module

import Simuliris.BaseLogic.GenHeapBij

namespace Simuliris.Test
open GenHeapBij Iris Iris.BI Iris.Std Iris.Algebra
variable {GF : BundledGFunctors} [g : GenSimHeapGS Ident Nat Bool Nat GF]
local stepindex Nat
local bi (IProp GF)

-- Distinct location and value types. Insert a related pair into a fresh
-- bijection, open that pair, then return it and retain the persistent link.
private theorem insertAccess (R : Bool → Nat → IProp GF)
    [pre : GenHeapBijGpreS Ident Nat Bool Nat GF] (l : Ident) (k : Nat) (b : Bool) (n : Nat) :
    ⊢ pointsto (hG := g.genHeapInGTarget) l (.own 1) b -∗
      pointsto (hG := g.genHeapInGSource) k (.own 1) n -∗ R b n ==∗
      ∃ hb : GenHeapBijGS Ident Nat Bool Nat GF,
        genHeapBijInv (hb := hb) R ∗ genHeapBijElem (hb := hb) l k := by
  iintro Ht Hs HR
  imod genHeapBij_init (pre := pre) R with ⟨%hb, H⟩
  letI := hb
  imod genHeapBij_insert (hb := hb) R l k b n $$ H Ht Hs HR with ⟨H, #Hlk⟩
  icases genHeapBij_access (hb := hb) R l k $$ H Hlk with
    ⟨%b', %n', Ht, Hs, HR, Hclose⟩
  imodintro
  iexists hb
  iframe Hlk
  iapply Hclose $$ %b' %n' Ht Hs HR

example [GenHeapBijGS Ident Nat Bool Nat GF] (l : Ident) (i j : Nat) :
    ⊢ l ↔h i -∗ l ↔h j -∗ ⌜i = j⌝ :=
  genHeapBij_func l i j

section Competing
variable [g₁ : GenSimHeapGS Nat Nat Bool Bool GF] [hb₁ : GenHeapBijGS Nat Nat Bool Bool GF]
    [g₂ : GenSimHeapGS Nat Nat Nat Nat GF] [hb₂ : GenHeapBijGS Nat Nat Nat Nat GF]

example (R : Bool → Bool → IProp GF) :
    genHeapBijInv (Lₜ := Nat) (Lₛ := Nat) R = genHeapBijInv (hb := hb₁) R := rfl

example (R : Nat → Nat → IProp GF) :
    genHeapBijInv (Lₜ := Nat) (Lₛ := Nat) R = genHeapBijInv (hb := hb₂) R := rfl

example (x y : Nat) :
    genHeapBijElem (Vₜ := Bool) (GF := GF) x y = genHeapBijElem (hb := hb₁) x y := by
  fail_if_success have _ : IProp GF := genHeapBijElem (Vₜ := Nat) (Vₛ := Bool) x y
  rfl

example (x y : Nat) :
    genHeapBijElem (Vₛ := Bool) (GF := GF) x y = genHeapBijElem (hb := hb₁) x y := rfl

example (x y : Nat) :
    Persistent (PROP := IProp GF) (genHeapBijElem (g := g₁) x y) := inferInstance

end Competing

#print axioms genHeapBij_agree
#print axioms genHeapBij_func
#print axioms genHeapBij_inj
#print axioms genHeapBij_access
#print axioms genHeapBij_insert
#print axioms genHeapBij_init_names
#print axioms genHeapBij_init
#print axioms insertAccess
end Simuliris.Test
