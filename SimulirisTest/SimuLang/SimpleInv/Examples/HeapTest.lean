module

import Simuliris.SimuLang.SimpleInv.Examples.HeapTest

namespace Simuliris.SimuLang.SimpleInv.Examples.Test
open HeapTest SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

example (π : ThreadId) (t s : Loc) :
    ⊢ t ↔h s -∗ sim (Λ := simpLang) val_rel π sl(!#t) sl(!#s) :=
  BijTest.test_bij_load π t s

#print axioms FixBI.test_load
#print axioms FixBI.test_store
#print axioms FixBI.test_alloc
#print axioms FixBI.test_free
#print axioms FixBI.test_freeN
#print axioms BijTest.test_load
#print axioms BijTest.test_store
#print axioms BijTest.test_insert
#print axioms BijTest.test_bij_store
#print axioms BijTest.test_bij_load
#print axioms BijTest.test_bij_free
end Simuliris.SimuLang.SimpleInv.Examples.Test
