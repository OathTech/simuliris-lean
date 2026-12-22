module

import Simuliris.TreeBorrows.StepsInv

namespace Simuliris.TreeBorrows.Test
open BorLang

private theorem zeroCopyResult {P : Prog} {l : Loc} {t : Tag} {σ σ' : State}
    {e : Expr} {fs : List Expr} (h : BaseStep P (.copy (.place l t 0)) σ e σ' fs) :
    fs = [] ∧ e = .val [] ∧ σ' = σ := by
  obtain ⟨rfl, ts, v, rfl, rfl, _, hsz⟩ := head_copy_inv _ _ _ _ _ _ _ _ h
  rcases hsz with ⟨_, _, hn⟩|⟨_, rfl, rfl⟩
  · exact (hn rfl).elim
  · exact ⟨rfl, rfl, rfl⟩

private theorem writeChangesTrees {P : Prog} {l : Loc} {t : Tag} {σ σ' : State} {sz : Nat}
    {v : Value} {e : Expr} {fs : List Expr}
    (h : BaseStep P (.write (.place l t sz) (.val v)) σ e σ' fs) (hne : σ'.strs ≠ σ.strs) :
    sz ≠ 0 ∧ TreesContain t σ.strs l.1 := by
  obtain ⟨_, _, _, rfl, _, _, hsz⟩ := head_write_inv _ _ _ _ _ _ _ _ _ h
  rcases hsz with ⟨ht, _, hn⟩|⟨_, he⟩
  · exact ⟨hn, ht⟩
  · exact (hne he).elim

#print axioms head_free_inv
#print axioms head_copy_inv
#print axioms head_write_inv
#print axioms head_retag_inv
#print axioms head_initCall_inv
#print axioms head_endCall_inv
#print axioms head_alloc_inv
#print axioms zeroCopyResult
#print axioms writeChangesTrees

end Simuliris.TreeBorrows.Test
