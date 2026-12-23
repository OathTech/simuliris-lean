module

import Simuliris.TreeBorrows.StepsProgress

namespace Simuliris.TreeBorrows.Test
open BorLang

private theorem allocAndPreserve (P : Prog) (σ : State) (n : Nat)
    (hw : StateWf σ) (hn : 0 < n) :
    ∃ σ', BaseStep P (.alloc n) σ (.place (freshBlock σ.shp, 0) σ.snp n) σ' [] ∧ StateWf σ' := by
  have hs := alloc_base_step P σ n hw hn
  exact ⟨_, hs, base_step_wf hs hw⟩

private theorem findFailure {m : GMap Int Bool}
    (h : memApplyRange' (fun x => x) (-2, 3) m = none) :
    ∃ z : Int, -2 ≤ z ∧ z ≤ 0 ∧ m[z]? = none := by
  obtain ⟨z, hr, hx⟩ := (mem_apply_range'_fail_condition _ _ _).mp h
  dsimp [Range'Contains, Loc'] at hr
  exact ⟨z, by omega, by omega, hx⟩

private theorem sameRead {l : Loc} {n : Nat} {h h' : Mem} {v : Value}
    (hr : readMem l n h = some v) (same : ∀ i : Nat, i < n → h'[l +ₗ i]? = h[l +ₗ i]?) :
    readMem l n h' = some v := by
  obtain ⟨hlen, hv⟩ := readMem_values _ _ _ _ hr
  exact readMem_values' _ _ _ _ hlen fun i hi => (same _ hi).trans (hv _ hi)

#print axioms alloc_base_step
#print axioms apply_access_fail_condition
#print axioms mem_apply_range'_fail_condition
#print axioms itemApplyAccess_isSome_iff
#print axioms all_access_compatible_implies_access_success
#print axioms dealloc_base_step'
#print axioms readMem_values'
#print axioms copy_base_step'
#print axioms write_base_step'
#print axioms endCall_base_step
#print axioms allocAndPreserve
#print axioms findFailure
#print axioms sameRead

end Simuliris.TreeBorrows.Test
