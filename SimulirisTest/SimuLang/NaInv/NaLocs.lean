module

import Simuliris.SimuLang.NaInv.NaLocs

namespace Simuliris.SimuLang.NaInv.Test
open SimpLang Iris NaLocsState
local notation "Col" => GMap Loc (Loc × NaLocsState)

-- A fresh thread starts with no contribution at any address. Two
-- readers accumulate, while an exclusive writer conflicts even with
-- a single reader. The two empty options have different meanings.
example (cols : List Col) (l : Loc) (q : Option Qp) :
    AllocRelPred (cols ++ [∅]) l q ↔ AllocRelPred cols l q := by
  unfold AllocRelPred
  rw [combineNaLocsList_snoc_empty]

example (l t s : Loc) (q r : Qp) :
    combineNaLocsList [(∅ : Col).insert l (t, naRead q), (∅ : Col).insert l (s, naRead r)] l =
      some (some (naRead (q + r))) := by
  simp [combineNaLocsList, combineNaLocs]

example (l t s : Loc) (q : Qp) (r : Option Qp) :
    ¬ AllocRelPred [(∅ : Col).insert l (t, naExcl), (∅ : Col).insert l (s, naRead q)] l r := by
  simp [AllocRelPred, combineNaLocsList, combineNaLocs]

-- Use the load-side conflict result at an empty current record. Other
-- threads may hold compatible read shares, so keep their sum explicit.
private theorem remainingReaders (cols : List Col) (P : SimpLang.Prog) (σ : State)
    (T : List Expr) (π : Nat) (K : Ectx) (l : Loc) (hw : NaLocsWf cols P σ T)
    (ht : T[π]? = some (fill K (.load .na1 sl(#l)))) (hlen : cols.length = T.length)
    (hc : cols[π]? = some ∅) :
    ∃ q, combineNaLocsList cols l = some (naRead <$> q) := by
  obtain ⟨q, h⟩ := naLocsWf_combined_state_load cols P σ T π K _ .na1 l ∅
    hw ht (by decide) hlen hc (fun _ _ => safe_reach_refl (Λ := simpLang) _ _ _ _
      (post_in_ectx_intro (Λ := simpLang) _ _ _ rfl))
  exact ⟨q, by simpa [combineNaLocs] using h⟩

#print axioms safe_reach_store
#print axioms safe_reach_load
#print axioms combineNaLocs_assoc
#print axioms combineNaLocsList_insert
#print axioms combineNaLocsList_delete
#print axioms naAltExec_load_stuck
#print axioms naAltExec_store_stuck
#print axioms naAltExec_free_stuck
#print axioms naLocsWf_combined_state_free
#print axioms naLocsWf_combined_state_store
#print axioms naLocsWf_insert_load
#print axioms naLocsWf_insert_store
#print axioms naLocsWf_store
#print axioms naLocsWf_load
#print axioms naLocsWf_alloc
#print axioms naLocsWf_free
#print axioms naLocsWf_fork
#print axioms naLocsInL_extend
#print axioms remainingReaders

end Simuliris.SimuLang.NaInv.Test
