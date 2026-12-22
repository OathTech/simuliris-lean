/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

import Simuliris.Iris.SubG
import Simuliris.Logic.Satisfiable
import Simuliris.BaseLogic.GenSimHeap

/-! Compare review/Metadata.v. The final theorem uses an allocated heap
to witness the distinction, including ownership of the chosen metadata. -/

namespace Simuliris.Review.Metadata
open Iris Iris.BI Iris.Std Iris.OFE Iris.COFE Iris.Algebra
local stepindex Nat

private def code {A : Type} [Pos.Countable A] (x : A) : Nat :=
  (Pos.Countable.encode x).toNat

example :
    [code true, code false, code (1 : Int), code (-1 : Int),
     code (none : Option Nat), code (some (0 : Nat)), code ((0, 0) : Nat × Nat),
     code ([0] : Ident)] = [2, 1, 3, 2, 2, 3, 26, 6] := rfl

section Named
variable {GF : BundledGFunctors} {γh γm : GName} [g : GenHeapGSNamed Nat Nat GF γh γm]
local bi (IProp GF)

theorem falseIsZero (l : Nat) (N : Namespace) :
    metaAt (hG := g) l N false = metaAt (hG := g) l N (0 : Nat) := by
  rw [metaAt_unseal]
  rfl

theorem trueExcludesZero (l : Nat) (N : Namespace) :
    ⊢ metaAt (hG := g) l N true -∗ metaAt (hG := g) l N (0 : Nat) -∗ ⌜False⌝ := by
  rw [← falseIsZero (g := g) l N]
  iintro A B
  ihave %h := metaAt_agree (hG := g) l N true false $$ A B
  contradiction

-- An encoder can be local to the client. This restores only the Boolean row.
section CompatibleBool

-- stdpp/countable.v:147–150
local instance stdppBool : Pos.Countable Bool where
  encode b := if b then .xH else .xO .xH
  decode p := match p with
    | .xH => some true
    | _ => some false
  decode_encode b := by cases b <;> rfl

theorem trueIsZero (l : Nat) (N : Namespace) :
    metaAt (hG := g) l N true = metaAt (hG := g) l N (0 : Nat) := by
  rw [metaAt_unseal]
  rfl

example (l : Nat) (N : Namespace) :
    ⊢ metaAt (hG := g) l N false -∗ metaAt (hG := g) l N (0 : Nat) -∗ ⌜False⌝ := by
  rw [← trueIsZero (g := g) l N]
  iintro A B
  ihave %h := metaAt_agree (hG := g) l N false true $$ A B
  contradiction

end CompatibleBool

end Named

private def sig : List GFunctor.{0,0,0} :=
  [⟨constOF (HeapView Nat (Agree (DiscreteO Nat)) (GMap Nat))⟩,
   ⟨constOF (HeapView Nat (Agree (DiscreteO GName)) (GMap Nat))⟩,
   ⟨constOF MetaUR⟩]

private abbrev heapGF := GFunctors.bundle sig
local bi (IProp heapGF)

def Difference : Prop :=
  ∃ γh γm, ∃ g : GenHeapGSNamed Nat Nat heapGF γh γm,
    metaAt (hG := g) 0 nroot true ≠ metaAt (hG := g) 0 nroot (0 : Nat)

private theorem allocate : ⊢ |==> ⌜Difference⌝ := by
  letI pre : GenHeapGpreS Nat Nat heapGF :=
    ⟨⟨SubG.elem (fs := sig) 0⟩, ⟨SubG.elem (fs := sig) 1⟩, SubG.elem (fs := sig) 2⟩
  imod genHeap_init_names (∅ : GMap Nat Nat) with ⟨%γh, %γm, H, -, -⟩
  let g : GenHeapGSNamed Nat Nat heapGF γh γm := ⟨pre⟩
  imod genHeap_alloc (hG := g) ∅ 0 0 (by simp) $$ H with ⟨-, -, T⟩
  imod metaAt_set (hG := g) ⊤ 0 true nroot (by rw [nclose_root]; exact fun _ => id) $$ T with #A
  imodintro
  by_cases he : metaAt (hG := g) 0 nroot true = metaAt (hG := g) 0 nroot (0 : Nat)
  · ihave B : metaAt (hG := g) 0 nroot (0 : Nat) $$ []
    · rw [← he]
      iexact A
    ihave %hf := trueExcludesZero (g := g) 0 nroot $$ A B
    contradiction
  · ipureintro
    exact ⟨γh, γm, g, he⟩

theorem counterexample : Difference :=
  sat_elim _ (sat_bupd _ (isat_intro _ allocate))

#print axioms counterexample

end Simuliris.Review.Metadata
