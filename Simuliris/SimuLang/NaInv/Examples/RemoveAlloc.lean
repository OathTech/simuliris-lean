/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/examples/remove_alloc.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.NaInv.Inv
public import Simuliris.SimuLang.NaInv.ReadonlyRefl
public import Simuliris.SimuLang.NaInv.Refl

/-! Eliminating a local allocation across three open expressions. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv.Examples.RemoveAlloc
open SimpLang Iris Iris.BI NaLocsState GMap

section RemoveAlloc
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.examples.remove_alloc.remove_alloc_opt]
def remove_alloc_opt (e₁ e₂ e₃ : Expr) : Expr :=
  sl(&e₁ ;; let: r := &e₂ in &e₃ ;; r)

@[rocq_alias simuliris.simulang.na_inv.examples.remove_alloc.remove_alloc]
def remove_alloc (e₁ e₂ e₃ : Expr) : Expr :=
  sl(let: x := ref #0 in
     &e₁ ;;
     x <- &e₂ ;;
     &e₃ ;;
     let: r := !x in
     &(Free(sl(x))) ;; r)

open Iris.Std.LawfulSet BigSepS

@[rocq_alias simuliris.simulang.na_inv.examples.remove_alloc.remove_alloc_sim]
theorem remove_alloc_sim (e₁ e₂ e₃ : Expr)
    (he₁ : freeVars e₁ ⊆ ofList [Ident.ofString "n"])
    (he₂ : freeVars e₂ ⊆ ofList [Ident.ofString "n"])
    (he₃ : freeVars e₃ ⊆ ofList [Ident.ofString "n"])
    (hw₁ : ExprWf e₁) (hw₂ : ExprWf e₂) (hw₃ : ExprWf e₃) :
    ⊢ log_rel (remove_alloc_opt e₁ e₂ e₃) (remove_alloc e₁ e₂ e₃) := by
  log_rel
  iintro %nt %ns #Hn !> %π Hc
  source_alloc x as Hmx Hfx
  sim_pures
  let mt := (∅ : GMap Ident Val).insert (Ident.ofString "n") nt
  let ms := (∅ : GMap Ident Val).insert (Ident.ofString "n") ns
  have hd : dom mt = dom ms := by simp only [mt, ms, dom_insert, dom_empty]
  have hdom (e : Expr) (h : freeVars e ⊆ ofList [Ident.ofString "n"]) :
      freeVars e ⊆ dom mt := by
    intro k hk
    have hm := mem_ofList.mpr (h k hk)
    simp only [List.mem_singleton] at hm
    subst k
    simp [mt]
  ihave #Hzip : substMapRel (Λ := simpLang) val_rel (dom mt) (mapZip mt ms) $$ []
  · unfold substMapRel
    apply bigSepS_intro
    intro k hk
    simp only [mt, dom_insert, dom_empty, mem_union, mem_singleton, mem_empty,
      _root_.or_false] at hk
    subst k
    iintro #H
    simp only [mt, ms, lookup_mapZip, Std.ExtTreeMap.getElem?_insert_self,
      Option.bind_some, Option.map_some]
    iexact H
  sim_bind (substMap _ _) (substMap _ _)
  to_sim
  iapply sim_refl locRel (fun p => naLocs p ∅) SimulangWf π mt ms e₁ _
    hd (hdom _ he₁) na_logRel_structural hw₁ $$ Hzip Hc
  iintro %u₁ %v₁ Hc -
  rw [show Expr.val u₁ = Simuliris.ofVal (Λ := simpLang) u₁ from rfl,
    show Expr.val v₁ = Simuliris.ofVal (Λ := simpLang) v₁ from rfl]
  iapply liftPost_val (Λ := simpLang) _ u₁ v₁
  sim_pures

  sim_bind (substMap _ _) (substMap _ _)
  to_sim
  iapply sim_refl locRel (fun p => naLocs p ∅) SimulangWf π mt ms e₂ _
    hd (hdom _ he₂) na_logRel_structural hw₂ $$ Hzip Hc
  iintro %u₂ %v₂ Hc Hv
  rw [show Expr.val u₂ = Simuliris.ofVal (Λ := simpLang) u₂ from rfl,
    show Expr.val v₂ = Simuliris.ofVal (Λ := simpLang) v₂ from rfl]
  iapply liftPost_val (Λ := simpLang) _ u₂ v₂
  sim_pures
  source_store
  sim_pures

  sim_bind (substMap _ _) (substMap _ _)
  to_sim
  iapply sim_refl locRel (fun p => naLocs p ∅) SimulangWf π mt ms e₃ _
    hd (hdom _ he₃) na_logRel_structural hw₃ $$ Hzip Hc
  iintro %u₃ %v₃ Hc -
  rw [show Expr.val u₃ = Simuliris.ofVal (Λ := simpLang) u₃ from rfl,
    show Expr.val v₃ = Simuliris.ofVal (Λ := simpLang) v₃ from rfl]
  iapply liftPost_val (Λ := simpLang) _ u₃ v₃
  sim_pures
  source_load
  source_free
  sim_pures
  sim_val
  imodintro
  iframe Hc Hv

end RemoveAlloc
end Simuliris.SimuLang.NaInv.Examples.RemoveAlloc
