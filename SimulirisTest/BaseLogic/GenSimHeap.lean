module

import Simuliris.BaseLogic.GenSimHeap
import Simuliris.Iris.SubG

namespace Simuliris.Test
open Iris Iris.BI Iris.Std Iris.OFE Iris.COFE Iris.Algebra
local stepindex Nat

example : @pointsto = @pointstoDef := by
  fail_if_success rfl
  funext L _ _ _ _ _ γh γm V GF hG
  exact @pointsto_unseal L _ _ _ _ _ γh γm V GF hG

example : @Simuliris.metaToken = @metaTokenDef := by
  fail_if_success rfl
  funext L _ _ _ _ _ γh γm V GF hG
  exact @metaToken_unseal L _ _ _ _ _ γh γm V GF hG

example : @metaAt = @metaAtDef := by
  fail_if_success rfl
  funext L _ _ _ _ _ γh γm V GF hG
  exact @metaAt_unseal L _ _ _ _ _ γh γm V GF hG

section
variable {GF : BundledGFunctors}
local bi (IProp GF)

-- Sealed metadata exposes the same cross-type equalities as stdpp.
-- The paired Rocq and Lean witnesses in review/Metadata also test allocation.
theorem metadataCodes {γh γm : GName} [g : GenHeapGSNamed Nat Nat GF γh γm]
    (l : Nat) (N : Namespace) :
    metaAt (hG := g) l N true = metaAt (hG := g) l N (0 : Nat) ∧
    metaAt (hG := g) l N (-1 : Int) = metaAt (hG := g) l N ((0, 0) : Nat × Nat) ∧
    metaAt (hG := g) l N (some (false, (-2 : Int))) = metaAt (hG := g) l N (38 : Nat) ∧
    metaAt (hG := g) l N ([0] : Ident) = metaAt (hG := g) l N (0 : UInt8) := by
  rw [metaAt_unseal]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Arbitrary discardable fractions use pointsto_combine_as, including
-- the case where the values have not yet been proved equal.
example {γh γm : GName} [hG : GenHeapGSNamed Ident Nat GF γh γm]
    (l : Ident) (a b : DFrac) (v w : Nat) :
    ⊢ pointsto (hG := hG) l a v -∗ pointsto (hG := hG) l b w -∗
      pointsto (hG := hG) l (a • b) v := by
  iintro H₁ H₂
  icombine H₁ H₂ as H
  iexact H

example {γh γm : GName} [hG : GenHeapGSNamed Ident Nat GF γh γm]
    (l : Ident) (p q : Qp) (v : Nat) :
    ⊢ pointsto (hG := hG) l (.own p) v -∗ pointsto (hG := hG) l (.own q) v -∗
      pointsto (hG := hG) l (.own (p + q)) v := by
  iintro H₁ H₂
  icombine H₁ H₂ as H
  iexact H

-- Both sides have the same key and value types. As in gen_heap_bij.v
-- only the named instances distinguish the two points-to predicates.
private theorem updateOne (gs : GenSimHeapGS Ident Ident Nat Nat GF)
    (σ : GMap Ident Nat) (l : Ident) (vₜ vₛ v : Nat) :
    ⊢ Simuliris.genHeapInterp (hG := gs.genHeapInGTarget) σ -∗
      pointsto (hG := gs.genHeapInGTarget) l (.own 1) vₜ -∗
      pointsto (hG := gs.genHeapInGSource) l (.own 1) vₛ ==∗
      Simuliris.genHeapInterp (hG := gs.genHeapInGTarget) (σ.insert l v) ∗
      pointsto (hG := gs.genHeapInGTarget) l (.own 1) v ∗
      pointsto (hG := gs.genHeapInGSource) l (.own 1) vₛ := by
  iintro Hσ Ht Hs
  fail_if_success imod Simuliris.genHeap_update (hG := gs.genHeapInGTarget) σ l vₛ v $$ Hσ Hs with Hu
  imod Simuliris.genHeap_update (hG := gs.genHeapInGTarget) σ l vₜ v $$ Hσ Ht with ⟨Hσ, Ht⟩
  imodintro
  iframe Hσ Ht Hs

example (gs : GenSimHeapGS Ident Ident Nat Nat GF)
    (l : Ident) (v : Nat) (N : Namespace) (E : CoPset) (he : (↑N : CoPset) ⊆ E) :
    ⊢ Simuliris.metaToken (hG := gs.genHeapInGSource) l E ==∗
      metaAt (hG := gs.genHeapInGSource) l N v ∗
      Simuliris.metaToken (hG := gs.genHeapInGSource) l (E \ (↑N : CoPset)) := by
  rw [(Simuliris.metaToken_difference (hG := gs.genHeapInGSource) l _ _ he).to_eq]
  iintro ⟨Ht, Hrest⟩
  imod metaAt_set (hG := gs.genHeapInGSource) _ _ v N (fun _ => id) $$ Ht with H
  imodintro
  iframe H Hrest

-- A countable key without a built-in ordering.
local instance : Ord Unit := Pos.Countable.ord Unit
local instance : Std.TransOrd Unit := Pos.Countable.transOrd Unit
local instance : Std.LawfulEqOrd Unit := Pos.Countable.lawfulEqOrd Unit

example [GenHeapGpreS Ident Bool GF] [GenHeapGpreS Unit Nat GF]
    (σₜ : GMap Ident Bool) (σₛ : GMap Unit Nat) :
    ⊢ |==> ∃ gs : GenSimHeapGS Ident Unit Bool Nat GF,
      Simuliris.genHeapInterp (hG := gs.genHeapInGTarget) σₜ ∗
      Simuliris.genHeapInterp (hG := gs.genHeapInGSource) σₛ := by
  imod genSimHeap_init σₜ σₛ with ⟨%gs, ⟨Ht, -⟩, Hs, -⟩
  iexists gs
  imodintro
  iframe Ht Hs

end

section
private def sig : List GFunctor.{0,0,0} :=
  [⟨constOF (HeapView Ident (Agree (DiscreteO Nat)) (GMap Ident))⟩,
   ⟨constOF (HeapView Ident (Agree (DiscreteO GName)) (GMap Ident))⟩,
   ⟨constOF MetaUR⟩]
private abbrev heapGF := GFunctors.bundle sig
local bi (IProp heapGF)

private theorem initialHeaps (σₜ σₛ : GMap Ident Nat) :
    ⊢ |==> ∃ gs : GenSimHeapGS Ident Ident Nat Nat heapGF,
      ([∗map] l ↦ v ∈ σₜ, pointsto (hG := gs.genHeapInGTarget) l (.own 1) v) ∗
      ([∗map] l ↦ v ∈ σₛ, pointsto (hG := gs.genHeapInGSource) l (.own 1) v) := by
  letI : GenHeapGpreS Ident Nat heapGF :=
    ⟨⟨SubG.elem (fs := sig) 0⟩, ⟨SubG.elem (fs := sig) 1⟩, SubG.elem (fs := sig) 2⟩
  imod genSimHeap_init σₜ σₛ with ⟨%gs, ⟨-, Ht, -⟩, -, Hs, -⟩
  iexists gs
  imodintro
  iframe Ht Hs
end

#print axioms pointsto_valid_2
#print axioms pointsto_combine
#print axioms pointsto_ne
#print axioms pointsto_unpersist
#print axioms Simuliris.metaToken_union
#print axioms Simuliris.metaToken_difference
#print axioms metaAt_agree
#print axioms metaAt_set
#print axioms metadataCodes
#print axioms Stdpp.Strings.posToString_stringToPos
#print axioms Stdpp.FoldCode.prodDecode_encode
#print axioms Simuliris.genHeap_alloc_big
#print axioms Simuliris.genHeap_valid
#print axioms Simuliris.genHeap_update
#print axioms Simuliris.genHeap_init_names
#print axioms genSimHeap_init
#print axioms updateOne
#print axioms initialHeaps

end Simuliris.Test
