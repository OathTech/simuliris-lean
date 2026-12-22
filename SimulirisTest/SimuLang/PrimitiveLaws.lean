module

import Simuliris.SimuLang.PrimitiveLaws
meta import Simuliris.SimuLang.PrimitiveLaws

namespace Simuliris.SimuLang.Test
open SimpLang GMap Iris Iris.BI
local stepindex Nat

section
variable {GF : BundledGFunctors} [pre : SHeapGpreS GF] [gs : SHeapGS GF]

-- Match the concrete projections chosen by Rocq with both classes in scope.
example : (inferInstance : HeapG GF) = gs.sheapG_heapG := rfl
example : (inferInstance : GenProgGpreS GF Ident Func) =
    gs.sheapG_genProgG.genProgInGTarget.genProgPreNameG := rfl

end

section
variable {GF : BundledGFunctors} [SHeapGpreS GF]
local bi (IProp GF)

-- The choice of invariant in gen_adequacy.v:39–41 can depend on the names
-- allocated by sheap_init. The updated state and table fact use this choice.
private theorem chooseAfterInit (Pₜ Pₛ : SimpLang.Prog) (gs : GMap Ident Val) (T : List Expr)
    (choose : SHeapGS GF → SHeapInv GF) :
    ⊢ |==> ∃ g : SHeapGS GF,
      (sheapInv (self := choose g) Pₛ (stateInit gs) T -∗
       stateInterp (self := sheapGS_simulirisGS (gs := g) (s := choose g)) Pₜ (stateInit gs) Pₛ (stateInit gs) T) ∗
      progsAre (s := sheapGS_simulirisGS (gs := g) (s := choose g)) Pₜ Pₛ := by
  imod sheap_init Pₜ gs Pₛ gs T with ⟨%g, Hinit⟩
  ihave ⟨Hsi, -, -, -, -, -, -, Hprog⟩ := Hinit $$ %(choose g)
  imodintro
  iexists g
  iframe

end

section
private abbrev gf := GFunctors.bundle sheapSig
example : gf (SHeapGpreS.sbijPreProgG (GF := gf)).genProgPreInG.τ = gf 3 :=
  (SHeapGpreS.sbijPreProgG (GF := gf)).genProgPreInG.transp
#guard (SHeapGpreS.sbijPreProgG (GF := gf)).genProgPreInG.τ == 3
example [gs : SHeapGS gf] : (inferInstance : HeapG gf) = gs.sheapG_heapG := rfl

end

section
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF] [SHeapInvStateIndependent (GF := GF)]
local bi (IProp GF)

-- Opening the scope must leave Lean's ordinary explicit applications intact.
example (f : FName) (fn₁ fn₂ : Func) :
    ⊢ f @ₜ fn₁ -∗ f @ₜ fn₂ -∗ ⌜fn₁ = fn₂⌝ :=
  @hasFun_target_agree GF _ f fn₁ fn₂

example (f : FName) (fn : Func) (v : Val) (π : ThreadId) (Ψ : Expr → IProp GF) :
    ⊢ f @ₛ fn -∗ sourceRed (Λ := simpLang) (applyFunc fn v) π Ψ -∗
      sourceRed (Λ := simpLang) (.call sl(f#f) (.val v)) π Ψ :=
  @sourceRed_call GF _ _ π f fn v Ψ

example (n : Ident) (Ψ : Expr → IProp GF) :
    ⊢ targetGlobal n -∗ targetRed (Λ := simpLang) sl(#(globalLoc n)) Ψ -∗
      targetRed (Λ := simpLang) (.globalVar n) Ψ :=
  @targetRed_global GF _ _ n Ψ

-- One state-independent instance provides all five support obligations.
example (o : Order) : SHeapInvSupportsLoad (GF := GF) o := inferInstance
example (o : Order) : SHeapInvSupportsStore (GF := GF) o := inferInstance
example : SHeapInvSupportsAlloc (GF := GF) := inferInstance
example : SHeapInvSupportsFree (GF := GF) := inferInstance
example : SHeapInvSupportsFork (GF := GF) := inferInstance

private theorem writeThenRead (π : ThreadId) (l : Loc) (v v' : Val) :
    ⊢ l ↦s v' -∗ sourceRed (Λ := simpLang)
      (.store .na1 sl(#l) (.val v)) π
      (fun _ => sourceRed (Λ := simpLang) (.load .na1 sl(#l)) π
        (fun t => iprop(⌜t = .val v⌝ ∗ l ↦s v))) := by
  iintro Hl
  iapply sourceRed_store_na π l v v' _ $$ Hl
  iintro Hl
  iapply sourceRed_base
  imodintro
  iapply sourceRed_load_na π l v _ 1 $$ Hl
  iintro Hl
  iapply sourceRed_base
  imodintro
  iframe Hl
  ipureintro
  rfl

end

section
local bi (IProp gf)

-- Recheck the mixed-instance case at the closed signature.
example [SHeapGS gf] [SHeapInv gf] [SHeapInvStateIndependent (GF := gf)]
    (π : ThreadId) (l : Loc) (v v' : Val) :
    ⊢ l ↦s v' -∗ sourceRed (Λ := simpLang)
      (.store .na1 sl(#l) (.val v)) π
      (fun _ => sourceRed (Λ := simpLang) (.load .na1 sl(#l)) π
        (fun t => iprop(⌜t = .val v⌝ ∗ l ↦s v))) :=
  writeThenRead π l v v'

end

#print axioms sheapGS_simulirisGS
#print axioms sheap_init
#print axioms targetRed_global
#print axioms sourceRed_global
#print axioms targetRed_allocN
#print axioms sourceRed_allocN
#print axioms targetRed_freeN
#print axioms sourceRed_freeN
#print axioms targetRed_load_sc
#print axioms sourceRed_load_sc
#print axioms targetRed_load_na
#print axioms sourceRed_load_na
#print axioms targetRed_store_sc
#print axioms sourceRed_store_sc
#print axioms targetRed_store_na
#print axioms sourceRed_store_na
#print axioms targetRed_call
#print axioms sourceRed_call
#print axioms sim_call
#print axioms sim_fork
#print axioms sim_while_while
#print axioms sim_while_rec
#print axioms sim_rec_while
#print axioms sim_rec_rec
#print axioms chooseAfterInit
#print axioms writeThenRead

end Simuliris.SimuLang.Test
