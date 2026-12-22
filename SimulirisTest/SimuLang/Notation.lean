module

import Simuliris.SimuLang.Notation

-- Sequencing is available even when the scoped Seq notation is closed.
example : sl(x ;; y) = sl(let: _ := x in y) := rfl

open Simuliris Simuliris.SimuLang Simuliris.SimuLang.SimpLang

-- Macro expansion scopes and escaped-identifier delimiters are Lean syntax.
local macro "slGeneratedLet" : term => `(sl(let: x := y in x))
example : slGeneratedLet = sl(let: "x" := "y" in "x") := rfl
example : sl(«x+y») = sl("x+y") := rfl

example (n : Int) (b : Bool) (l : Loc) :
    sv((#n, #b, #l)) = .pair (.pair (.lit (.int n)) (.lit (.bool b))) (.lit (.loc l)) := rfl

example (f : Ident) (v : Val) :
    sl((f#f, &v, #())) = .pair (.pair (.val (.lit (.fn f))) (.val v)) (.val (.lit .unit)) := rfl

example : sv(()) = BaseLit.unit := rfl
example : sv(f#"main") = .lit (.fn (Ident.ofString "main")) := rfl
example : sl(#(-2)) = .val (.lit (.int (-2))) := rfl
example (i : Ident) (body : Expr) : sl(λ: &i, &body) = (i, body) := rfl

example (e : Expr) : sl(match: &e with InjR r => r | InjL l => l end) =
    sl(match: &e with InjL l => l | InjR r => r end) := rfl

example (e : Expr) : sl(match: &e with SOME x => x | NONE => #() end) =
    sl(match: &e with NONE => #() | SOME x => x end) := rfl

example : sv(SOMEV NONEV) = .injR (.injL (.lit .unit)) := rfl
example : sl(SOME NONE) = .injR (.injL (.val (.lit .unit))) := rfl
example : sl(SOME !x + #1) = sl(SOME (!x) + #1) := rfl
example : sl(SOME !ˢᶜx) = sl(SOME (!ˢᶜx)) := rfl

example (e : Expr) (x : Binder) : sl(let: &x := #true in &e) = .let_ x (.val (.lit (.bool true))) e :=
  rfl

example (e : Expr) : sl(let: _ := #1 in &e) = Seq(sl(#1), e) := rfl
example (e : Expr) : SeqEctx(e) = EctxItem.let_ .anon e := rfl
example (e : Expr) : sl(ref &e) = Alloc(e) := rfl
example (e : Expr) : Free(e) = Expr.freeN sl(#1) e := rfl

-- The operator following the quotation's subterm must stay outside its final branch.
/-- info: sl((if: #true then #1 else #2) + #3) : Expr -/
#guard_msgs in
#check sl((if: #true then #1 else #2) + #3)

/-- info: sl((let: "x" := #0 in "x") ;; "w") : Expr -/
#guard_msgs in
#check sl((let: x := #0 in x) ;; w)

section
variable (i : Int)

/-- info: sl(#(i + 1 : Int)) : Expr -/
#guard_msgs in
#check sl(#((i + 1) : Int))

end

example : sl(a + b * c quot d) = sl(a + (b * (c quot d))) := rfl
example : sl(a * b rem c +ₗ d ≪ e) = sl((a * (b rem c)) +ₗ (d ≪ e)) := rfl
example : sl(a - b - c ≫ d) = sl((a - b) - (c ≫ d)) := rfl
example : sl(a ≠ b) = sl(~(a = b)) := rfl
example : sl((-x ≤ y) && (x < z)) = sl(if: ((-x) ≤ y) then (x < z) else #false) := rfl
example : sl(a || b) = sl(if: a then #true else b) := rfl

example : sl(#false = #false && #false) = sl(#false = (#false && #false)) := rfl
example : sl(#true || #false = #true) = sl((#true || #false) = #true) := rfl
example : sl(a && b * c) = sl((a && b) * c) := rfl
example : sl(a || b + c) = sl((a || b) + c) := rfl
example : sl(a <- b <-ˢᶜ c) = sl((a <- b) <-ˢᶜ c) := rfl

-- Negating the entire conditional changes the result of this program.
theorem Simuliris.SimuLang.Test.negateConjunction (p : SimpLang.Prog) (s : State) :
    PrimStep (Λ := simpLang) p sl(~ #true && #false) s sl(~ #false) s [] ∧
    PrimStep (Λ := simpLang) p sl(~ #false) s sl(#true) s [] := by
  constructor
  · exact prim_step' (Λ := simpLang) p [.unOp .neg] sl(#true && #false) s sl(#false) s []
      (BaseStep.ifTrue _ _ _)
  · exact base_prim_step (Λ := simpLang) _ _ _ _ _ _ (BaseStep.unOp _ _ _ _ rfl)

#print axioms Simuliris.SimuLang.Test.negateConjunction

example (l : Loc) : sl(#l <- !ˢᶜx ;; #l <-ˢᶜ !x ;; #()) =
    .let_ .anon (.store .na1 sl(#l) (.load .sc sl(x)))
      (.let_ .anon (.store .sc sl(#l) (.load .na1 sl(x))) sl(#())) := rfl

example : sl(λ: "x", let: y := ref "x" in while: !y < #10 do y <- !y + #1 od) =
    (Ident.ofString "x", .let_ (.named (Ident.ofString "y")) (Alloc(sl(x)))
      (.while_ sl(!y < #10) sl(y <- !y + #1))) := rfl
