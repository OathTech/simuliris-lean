module

import Simuliris.SimuLang.Heapbij

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [HeapBijGS GF] [gs : SHeapGS GF]
local stepindex Nat
local bi (IProp GF)

-- The read path in simple_inv/inv.v:47–55 closes the same allocation
-- while retaining the persistent relation on the two returned values.
private theorem fullRead (L : GSet (Block × Block)) (t s : Block) (o : Int)
    (σₛ σₜ : State) (m : Nat) (v : Val)
    (hl : σₛ.heap[Loc.mk s o]? = some (.read m, v)) :
    ⊢ heapbijInterp L (fun _ _ q => q = some 1) -∗ blockRel t s -∗
      heapCtx gs.sheapG_heapSource σₛ -∗ heapCtx gs.sheapG_heapTarget σₜ -∗
      heapbijInterp L (fun _ _ q => q = some 1) ∗
        ∃ w, ⌜σₜ.heap[Loc.mk t o]? = some (.read m, w)⌝ ∗ genValRel locRel w v := by
  iintro Hinv Hbij Hs Ht
  icases heapbij_access $$ Hinv Hbij with ⟨%_, Halloc, Hclose⟩
  ihave #Hread := allocRel_read true t s σₛ σₜ o v (.read m) (fun _ _ q => q = some 1)
    hl (fun _ h => ⟨1, h, rfl⟩) $$ Halloc Hs Ht
  icases Hread with ⟨%st, %w, %h, %he, #Hv⟩
  change st = .read m at he
  subst st
  isplitl [Hclose Halloc]
  · iapply Hclose $$ %_ %(fun _ _ _ _ _ _ h => h) Halloc
  · iexists w
    iframe Hv
    ipureintro
    exact h

-- Extract at exactly one offset and give the same pair of shares back.
-- The remainder can be either another share or no ownership at all.
private theorem lendReturn (t s : Block) (o : Int) (σ : State) (v : Val) (st : Nat)
    (total share : Qp) (qRest : Option Qp)
    (hl : σ.heap[Loc.mk s o]? = some (.read st, v))
    (hsum : match qRest with | some r => total = share + r | none => total = share)
    (hzero : qRest = none → st = 0) :
    ⊢ allocRel t s (fun _ _ q => q = some total) -∗ heapCtx gs.sheapG_heapSource σ ==∗
      allocRel t s (fun _ _ q => q = some total) ∗ heapCtx gs.sheapG_heapSource σ := by
  iintro Ha Hσ
  let P := fun (_ _ : Loc) (q : Option Qp) => q = some total
  let P' := fun (x _ : Loc) (q : Option Qp) => q = if x.idx = o then qRest else some total
  imod allocRel_remove_frac P' P total qRest share t s σ o v st hl (fun _ h => h)
    (by simp [P']) (fun q o' hne h => by simpa [P', Ne.symm hne] using h) hsum hzero
    $$ Ha Hσ with ⟨%w, Ht, Hs, Hv, Ha, Hσ⟩
  iapply allocRel_add_frac P P' share t s σ o v w ?_ ?_ $$ Ha Ht Hs Hv Hσ
  · intro q h
    simp only [P', ite_true] at h
    subst q
    cases qRest <;> simp_all [P]
  · intro q o' he h
    simpa [P', Ne.symm he] using h

#print axioms heapbij_loc_agree
#print axioms heapbij_loc_shift
#print axioms allocRel_mono
#print axioms allocRel_read
#print axioms allocRel_write
#print axioms allocRel_free
#print axioms allocRel_P_holds
#print axioms allocRel_remove_frac
#print axioms allocRel_add_frac
#print axioms heapbij_init
#print axioms heapbij_access
#print axioms heapbij_insertN
#print axioms heapbij_insert_globals
#print axioms heapbij_blockSize_ne
#print axioms fullRead
#print axioms lendReturn

end Simuliris.SimuLang.Test
