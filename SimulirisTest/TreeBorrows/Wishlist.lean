module

import Simuliris.TreeBorrows.Wishlist

namespace Simuliris.TreeBorrows.Test
open BorLang

-- All three families of laws are available from this import alone.
example (c : CallId) (σ σ' : State) (M : CallMap) (P : Tag → Loc → Prop)
    (l : Loc) (t : Tag) (tk : TagKind) (sc : Scalar)
    (hc : c ∈ σ.scs) (ha : treesAccessAllProtectedInitialized σ.scs c σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs \ {c} = σ'.scs)
    (hnc : σ.snc = σ'.snc) (hnp : σ.snp = σ'.snp) (hw : StateWf σ)
    (hcall : CallSetInterp P M σ) (hlc : LocControlled l t tk sc σ) :
    CallSetInterp P (M.erase c) σ' ∧ LocControlled l t tk sc σ' ∧
      treesRelDec σ'.strs l.1 t t = .child .this :=
  ⟨callSetInterp_remove c M σ σ' P hnc hnp hs hh hw ha hcall,
   loc_controlled_trees_access_all_protected_initialized l c sc σ σ' t tk hc ha hh hs hnc hnp hw hlc,
   trees_rel_dec_refl _ _ _⟩

end Simuliris.TreeBorrows.Test
