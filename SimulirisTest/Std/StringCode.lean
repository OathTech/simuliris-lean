module

import Simuliris.Std.FiniteMap
import Simuliris.Std.StringCode

open Simuliris Simuliris.Stdpp.Strings

-- Eval vm_compute in (encode "abc").
example : (stringToPos (Ident.ofString "abc")).toNat = 23290465 := rfl
example : (stringToPos [0, 255]).toNat = 130816 := rfl

#print axioms stringToPos_inj
