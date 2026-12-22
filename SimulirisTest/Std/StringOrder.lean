module

import Simuliris.Std.StringOrder

open Simuliris Simuliris.Stdpp.Strings

-- Eval vm_compute in (encode "abc").
example : (stringToPos (Ident.ofString "abc")).toNat = 23290465 := rfl
example : (stringToPos [0, 255]).toNat = 130816 := rfl

-- The `elements` example contains an empty key and several prefixes.
example :
    elements {Ident.ofString "x", Ident.ofString "y", Ident.ofString "z",
      [], Ident.ofString "xx", Ident.ofString "xxA", Ident.ofString "a",
      Ident.ofString "b", Ident.ofString "X", Ident.ofString "Z"} =
    ["y", "a", "z", "Z", "b", "xxA", "xx", "x", "X", ""].map Ident.ofString := rfl

#print axioms stringToPos_inj
#print axioms elements_eq
#print axioms elements_traversal
