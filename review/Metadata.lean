/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

import Simuliris.Iris.SubG
import Simuliris.Std.FiniteMapFold
import Simuliris.Logic.Satisfiable
import Simuliris.BaseLogic.GenSimHeap

/-! Compare review/Metadata.v. The default Simuliris encodings agree with
stdpp on these payloads, including combinations of different types. -/

-- The scoped instances do not change Iris-Lean's defaults outside Simuliris.
example : (Pos.Countable.encode true).toNat = 2 := rfl

namespace Simuliris.Review.Metadata
open Iris Iris.BI Iris.Std Iris.OFE Iris.COFE Iris.Algebra
local stepindex Nat

private def code {A : Type} [Pos.Countable A] (x : A) : Nat :=
  (Pos.Countable.encode x).toNat

example :
    [code true, code false, code (1 : Int), code (-1 : Int),
     code (none : Option Nat), code (some (0 : Nat)), code ((0, 0) : Nat × Nat),
     code ([0] : Ident), code (255 : UInt8), code ([0, 255] : Ident),
     code [true, false], code (some (false, (-2 : Int))), code (some (none : Option Bool)),
     code (Sum.inr true : Nat ⊕ Bool), code ((0 : Nat), some (true, false)),
     @code (List UInt8) Pos.instCountableList [0]] =
    [1, 2, 2, 3, 1, 2, 3, 256, 511, 130816, 104, 39, 2, 3, 137, 393216] := rfl

private def smallMap : GMap Nat Bool := ((∅ : GMap Nat Bool).insert 0 false).insert 1 true

open Stdpp.FoldCode in
theorem mapCode : (Pos.Countable.encode smallMap).toNat = 25520 := by
  have hp : smallMap.toList.Perm [(1, true), (0, false)] := .swap (1, true) (0, false) []
  have ht : Traversal [.xO .xH, .xH] :=
    .node (some ()) (.node (some ()) .empty .empty) .empty
  change (Pos.Countable.encode
    (enumerate (Pos.Countable.encode ∘ Prod.fst) smallMap.toList)).toNat = _
  rw [enumerate_eq_of_traversal (Pos.Countable.encode ∘ Prod.fst) hp ht]
  rfl

#print axioms mapCode

section Named
variable {GF : BundledGFunctors} {γh γm : GName} [g : GenHeapGSNamed Nat Nat GF γh γm]
local bi (IProp GF)

theorem trueIsZero (l : Nat) (N : Namespace) :
    metaAt (hG := g) l N true = metaAt (hG := g) l N (0 : Nat) := by
  rw [metaAt_unseal]
  rfl

theorem falseExcludesZero (l : Nat) (N : Namespace) :
    ⊢ metaAt (hG := g) l N false -∗ metaAt (hG := g) l N (0 : Nat) -∗ ⌜False⌝ := by
  rw [← trueIsZero (g := g) l N]
  iintro A B
  ihave %h := metaAt_agree (hG := g) l N false true $$ A B
  contradiction

-- The caller can still supply its own countability instance.
example (l : Nat) (N : Namespace) :
    letI := Pos.instCountableBool
    metaAt (hG := g) l N false = metaAt (hG := g) l N (0 : Nat) := by
  rw [metaAt_unseal]
  rfl

end Named

private def sig : List GFunctor.{0,0,0} :=
  [⟨constOF (HeapView Nat (Agree (DiscreteO Nat)) (GMap Nat))⟩,
   ⟨constOF (HeapView Nat (Agree (DiscreteO GName)) (GMap Nat))⟩,
   ⟨constOF MetaUR⟩]

private abbrev heapGF := GFunctors.bundle sig
local bi (IProp heapGF)

def Agreement : Prop :=
  ∃ γh γm, ∃ g : GenHeapGSNamed Nat Nat heapGF γh γm,
    metaAt (hG := g) 0 nroot true = metaAt (hG := g) 0 nroot (0 : Nat) ∧
    metaAt (hG := g) 0 nroot false ≠ metaAt (hG := g) 0 nroot (0 : Nat)

private theorem allocate : ⊢ |==> ⌜Agreement⌝ := by
  letI pre : GenHeapGpreS Nat Nat heapGF :=
    ⟨⟨SubG.elem (fs := sig) 0⟩, ⟨SubG.elem (fs := sig) 1⟩, SubG.elem (fs := sig) 2⟩
  imod genHeap_init_names (∅ : GMap Nat Nat) with ⟨%γh, %γm, H, -, -⟩
  let g : GenHeapGSNamed Nat Nat heapGF γh γm := ⟨pre⟩
  imod genHeap_alloc (hG := g) ∅ 0 0 (by simp) $$ H with ⟨-, -, T⟩
  imod metaAt_set (hG := g) ⊤ 0 false nroot (by rw [nclose_root]; exact fun _ => id) $$ T with #A
  imodintro
  by_cases he : metaAt (hG := g) 0 nroot false = metaAt (hG := g) 0 nroot (0 : Nat)
  · ihave B : metaAt (hG := g) 0 nroot (0 : Nat) $$ []
    · rw [← he]
      iexact A
    ihave %hf := falseExcludesZero (g := g) 0 nroot $$ A B
    contradiction
  · ipureintro
    exact ⟨γh, γm, g, trueIsZero (g := g) 0 nroot, he⟩

theorem allocatedMetadata : Agreement :=
  sat_elim _ (sat_bupd _ (isat_intro _ allocate))

#print axioms allocatedMetadata

end Simuliris.Review.Metadata
