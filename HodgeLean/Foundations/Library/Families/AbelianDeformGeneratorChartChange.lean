module

import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Comparison of Čech restrictions for different choices of chart indices. -/

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

universe u

open Stacks.CategoryTheory.CechComplex (inter interMap interπ)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

-- On module-valued cochains the projections give the product of the component modules.
private theorem cochain_projections_bijective
    {S : Type u} [CommRing S] {E Index : Type u} [Category E] [Limits.HasFiniteProducts E]
    (U : Index → E) (B : Eᵒᵖ ⥤ ModuleCat.{u} S) (n : ℕ) :
    Function.Bijective (fun (x : ((cechComplexFunctor U).obj B).X n) s =>
      (Stacks.CategoryTheory.CechComplex.π U B n s).hom x) := by
  letI : Limits.HasProducts.{u} (ModuleCat.{u} S) :=
    fun J => ModuleCat.hasLimitsOfShape (J := Discrete J) (R := S)
  let span (x : ((cechComplexFunctor U).obj B).X n) := ModuleCat.ofHom (LinearMap.toSpanSingleton S _ x)
  constructor
  · intro x y h
    have he : span x = span y := by
      apply Stacks.CategoryTheory.CechComplex.hom_ext (A := ModuleCat.{u} S) U B (n := n)
      intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (Stacks.CategoryTheory.CechComplex.π U B n s).hom (r • x) =
        (Stacks.CategoryTheory.CechComplex.π U B n s).hom (r • y)
      rw [map_smul, map_smul]
      exact congrArg (fun z => r • z) (congrFun h s)
    exact (LinearMap.toSpanSingleton_apply_one S _ x).symm.trans
      ((ConcreteCategory.congr_hom he (1 : S)).trans (LinearMap.toSpanSingleton_apply_one S _ y))
  · intro g
    let k (s) : ModuleCat.of S S ⟶ B.obj (Opposite.op (inter U s)) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton S _ (g s))
    refine ⟨(Stacks.CategoryTheory.CechComplex.lift U B k).hom 1, funext fun s => ?_⟩
    exact (ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.lift_comp_π U B k s)
      (1 : S)).trans (LinearMap.toSpanSingleton_apply_one S _ (g s))

section ChartChange

open Stacks.CategoryTheory.CechComplex (interLift lift lift_comp_π d_comp_π d_zero_comp_π)

private theorem chartChangeModuleProducts {S : Type u} [CommRing S] :
    Limits.HasProducts.{u} (ModuleCat.{u} S) :=
  fun J => ModuleCat.hasLimitsOfShape (J := Discrete J) (R := S)

attribute [local instance] chartChangeModuleProducts

variable {S : Type u} [CommRing S] {E : Type u} [Preorder E] [Limits.HasFiniteProducts E]
    {Index : Type u} (U : Index → E) (P : Eᵒᵖ ⥤ ModuleCat.{u} S)

private noncomputable def restrictTupleCochain {n : ℕ} {W : E}
    (t : Fin (n + 1) → Index) (h : ∀ i, W ⟶ U (t i)) :
    ((cechComplexFunctor U).obj P).X n ⟶ P.obj (Opposite.op W) :=
  cechπ U P n t ≫ P.map (interLift U h).op

private theorem restrictTupleCochain_face {n : ℕ} {W : E} (t : Fin (n + 2) → Index)
    (h : W ⟶ inter U t) (i : Fin (n + 2)) (s : Fin (n + 1) → Index)
    (hs : t ∘ i.succAbove = s) (hsW : ∀ j, W ⟶ U (s j)) :
    (cechπ U P n (t ∘ i.succAbove) ≫ P.map (interMap U t i.succAbove).op) ≫ P.map h.op =
      restrictTupleCochain U P s hsW := by
  subst s
  unfold restrictTupleCochain
  rw [Category.assoc, ← P.map_comp] <;>
    exact congrArg (fun k => cechπ U P n (t ∘ i.succAbove) ≫ P.map k) (Subsingleton.elim _ _)

private noncomputable abbrev restrictPairCochain {W : E} (a b : Index)
    (ha : W ⟶ U a) (hb : W ⟶ U b) :=
  restrictTupleCochain U P (n := 1) (W := W) ![a, b] (fun i => homOfLE (show W ≤ U (![a, b] i) by
    fin_cases i
    · exact leOfHom ha
    · exact leOfHom hb))

set_option maxHeartbeats 400000 in
private theorem cocycle_restrict_triangle {W : E} (a b c : Index)
    (ha : W ⟶ U a) (hb : W ⟶ U b) (hc : W ⟶ U c)
    (z : ((cechComplexFunctor U).obj P).X 1)
    (hz : (((cechComplexFunctor U).obj P).d 1 2).hom z = 0) :
    (restrictPairCochain U P b c hb hc).hom z -
      (restrictPairCochain U P a c ha hc).hom z +
      (restrictPairCochain U P a b ha hb).hom z = 0 := by
  let t : Fin 3 → Index := ![a, b, c]
  let h : W ⟶ inter U t := interLift U (fun i => homOfLE (show W ≤ U (t i) by
    fin_cases i
    · exact leOfHom ha
    · exact leOfHom hb
    · exact leOfHom hc))
  let face (i : Fin 3) := cechπ U P 1 (t ∘ i.succAbove) ≫ P.map (interMap U t i.succAbove).op
  have hd := d_comp_π U P 1 t
  rw [Fin.sum_univ_three] at hd
  change _ = (1 : ℤ) • face 0 + (-1 : ℤ) • face 1 + (1 : ℤ) • face 2 at hd
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at hd
  have h₀ : face 0 ≫ P.map h.op = restrictPairCochain U P b c hb hc :=
    restrictTupleCochain_face U P t h 0 _ (by funext i; fin_cases i <;> rfl) _
  have h₁ : face 1 ≫ P.map h.op = restrictPairCochain U P a c ha hc :=
    restrictTupleCochain_face U P t h 1 _ (by funext i; fin_cases i <;> rfl) _
  have h₂ : face 2 ≫ P.map h.op = restrictPairCochain U P a b ha hb :=
    restrictTupleCochain_face U P t h 2 _ (by funext i; fin_cases i <;> rfl) _
  have hd' := congrArg (fun k => k ≫ P.map h.op) hd
  rw [Preadditive.add_comp, Preadditive.sub_comp, h₀, h₁, h₂] at hd'
  have heval := ConcreteCategory.congr_hom hd' z
  change (P.map h.op).hom ((cechπ U P 2 t).hom ((((cechComplexFunctor U).obj P).d 1 2).hom z)) =
    (restrictPairCochain U P b c hb hc).hom z - (restrictPairCochain U P a c ha hc).hom z +
      (restrictPairCochain U P a b ha hb).hom z at heval
  rw [hz, map_zero, map_zero] at heval
  exact heval.symm

private theorem chartChange_cocycleDifference {W : E} (a b a' b' : Index)
    (ha : W ⟶ U a) (hb : W ⟶ U b) (ha' : W ⟶ U a') (hb' : W ⟶ U b')
    (z : ((cechComplexFunctor U).obj P).X 1)
    (hz : (((cechComplexFunctor U).obj P).d 1 2).hom z = 0) :
    (restrictPairCochain U P a' b' ha' hb').hom z - (restrictPairCochain U P a b ha hb).hom z =
      (restrictPairCochain U P b b' hb hb').hom z - (restrictPairCochain U P a a' ha ha').hom z := by
  have h₀ := cocycle_restrict_triangle U P a b b' ha hb hb' z hz
  have h₁ := cocycle_restrict_triangle U P a a' b' ha ha' hb' z hz
  linear_combination (norm := abel) h₁ - h₀

private noncomputable def chartChangeCorrection {RefinedIndex : Type u} (V : RefinedIndex → E)
    (l r : RefinedIndex → Index) (hl : ∀ i, V i ⟶ U (l i)) (hr : ∀ i, V i ⟶ U (r i)) :
    ((cechComplexFunctor U).obj P).X 1 ⟶ ((cechComplexFunctor V).obj P).X 0 :=
  lift V P fun s =>
    restrictPairCochain U P (l (s 0)) (r (s 0)) (interπ V s 0 ≫ hl (s 0)) (interπ V s 0 ≫ hr (s 0))

set_option maxHeartbeats 400000 in
private theorem chartChangeCorrection_d_apply {RefinedIndex : Type u} (V : RefinedIndex → E)
    (l r : RefinedIndex → Index) (hl : ∀ i, V i ⟶ U (l i)) (hr : ∀ i, V i ⟶ U (r i))
    (s : Fin 2 → RefinedIndex) (z : ((cechComplexFunctor U).obj P).X 1)
    (hz : (((cechComplexFunctor U).obj P).d 1 2).hom z = 0) :
    let old (i : Fin 2) := interπ V s i ≫ hl (s i)
    let new (i : Fin 2) := interπ V s i ≫ hr (s i)
    (cechπ V P 1 s).hom ((((cechComplexFunctor V).obj P).d 0 1).hom
      ((chartChangeCorrection U P V l r hl hr).hom z)) =
      (restrictPairCochain U P (r (s 0)) (r (s 1)) (new 0) (new 1)).hom z -
        (restrictPairCochain U P (l (s 0)) (l (s 1)) (old 0) (old 1)).hom z := by
  intro old new
  let m := chartChangeCorrection U P V l r hl hr
  have hface (i : Fin 2) :
      (m ≫ cechπ V P 0 (fun _ => s i)) ≫ P.map (interMap V s fun _ => i).op =
        restrictPairCochain U P (l (s i)) (r (s i)) (old i) (new i) := by
    dsimp only [m, chartChangeCorrection]
    rw [lift_comp_π]
    unfold restrictPairCochain restrictTupleCochain
    rw [Category.assoc, ← P.map_comp] <;>
      exact congrArg (fun k => cechπ U P 1 ![l (s i), r (s i)] ≫ P.map k) (Subsingleton.elim _ _)
  have hd := congrArg (fun k => m ≫ k) (d_zero_comp_π V P s)
  change m ≫ (((cechComplexFunctor V).obj P).d 0 1 ≫ cechπ V P 1 s) = _ at hd
  simp only [Preadditive.comp_sub, ← Category.assoc, hface] at hd
  exact (ConcreteCategory.congr_hom hd z).trans
    (chartChange_cocycleDifference U P _ _ _ _ (old 0) (old 1) (new 0) (new 1) z hz).symm

private noncomputable def chartRefinementCochainMap {RefinedIndex : Type u} (V : RefinedIndex → E)
    (r : RefinedIndex → Index) (hr : ∀ i, V i ⟶ U (r i)) :
    (cechComplexFunctor U).obj P ⟶ (cechComplexFunctor V).obj P :=
  AbelianDeformMorphism.cechComparison U V r P P
    (fun s => P.map (interLift U fun i => interπ V s i ≫ hr (s i)).op) (by
      intro n s i
      rw [← P.map_comp, ← P.map_comp] <;> exact congrArg P.map (Subsingleton.elim _ _))

private theorem chartRefinementCochainMap_apply {RefinedIndex : Type u} (V : RefinedIndex → E)
    (r : RefinedIndex → Index) (hr : ∀ i, V i ⟶ U (r i)) (s : Fin 2 → RefinedIndex)
    (z : ((cechComplexFunctor U).obj P).X 1) :
    (cechπ V P 1 s).hom (((chartRefinementCochainMap U P V r hr).f 1).hom z) =
      (restrictPairCochain U P (r (s 0)) (r (s 1))
        (interπ V s 0 ≫ hr (s 0)) (interπ V s 1 ≫ hr (s 1))).hom z := by
  let h : inter V s ⟶ inter U (r ∘ s) := interLift U fun i => interπ V s i ≫ hr (s i)
  have hs : r ∘ s = ![r (s 0), r (s 1)] := by
    funext i
    fin_cases i <;> rfl
  have he := ConcreteCategory.congr_hom
    (lift_comp_π V P (fun t => cechπ U P 1 (r ∘ t) ≫
      P.map (interLift U fun i => interπ V t i ≫ hr (t i)).op) s) z
  change _ = (cechπ U P 1 (r ∘ s) ≫ P.map h.op).hom z at he
  have hpair (t : Fin 2 → Index) (inc : inter V s ⟶ inter U t)
      (ht : t = ![r (s 0), r (s 1)]) :
      cechπ U P 1 t ≫ P.map inc.op =
        restrictPairCochain U P (r (s 0)) (r (s 1))
          (interπ V s 0 ≫ hr (s 0)) (interπ V s 1 ≫ hr (s 1)) := by
    subst t
    exact congrArg (fun k => cechπ U P 1 _ ≫ P.map k) (Subsingleton.elim _ _)
  exact he.trans (ConcreteCategory.congr_hom (hpair (r ∘ s) h hs) z)

private theorem chartRefinementCochainMap_sub {RefinedIndex : Type u} (V : RefinedIndex → E)
    (l r : RefinedIndex → Index) (hl : ∀ i, V i ⟶ U (l i)) (hr : ∀ i, V i ⟶ U (r i))
    (z : ((cechComplexFunctor U).obj P).X 1)
    (hz : (((cechComplexFunctor U).obj P).d 1 2).hom z = 0) :
    (((chartRefinementCochainMap U P V r hr).f 1).hom z) -
      (((chartRefinementCochainMap U P V l hl).f 1).hom z) =
      (((cechComplexFunctor V).obj P).d 0 1).hom ((chartChangeCorrection U P V l r hl hr).hom z) := by
  apply (cochain_projections_bijective V P 1).1
  funext s
  change (cechπ V P 1 s).hom (_ - _) = (cechπ V P 1 s).hom _
  rw [map_sub, chartRefinementCochainMap_apply, chartRefinementCochainMap_apply]
  exact (chartChangeCorrection_d_apply U P V l r hl hr s z hz).symm

private theorem chartRefinementCochainMap_homologyMap_eq {RefinedIndex : Type u}
    (V : RefinedIndex → E) (l r : RefinedIndex → Index)
    (hl : ∀ i, V i ⟶ U (l i)) (hr : ∀ i, V i ⟶ U (r i)) :
    HomologicalComplex.homologyMap (chartRefinementCochainMap U P V r hr) 1 =
      HomologicalComplex.homologyMap (chartRefinementCochainMap U P V l hl) 1 := by
  let C := (cechComplexFunctor U).obj P
  let B := (cechComplexFunctor V).obj P
  let left := chartRefinementCochainMap U P V l hl
  let right := chartRefinementCochainMap U P V r hr
  change HomologicalComplex.homologyMap right 1 = HomologicalComplex.homologyMap left 1
  rw [← cancel_epi (C.homologyπ 1), HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (B.homologyπ 1).hom ((HomologicalComplex.cyclesMap right 1).hom z) =
    (B.homologyπ 1).hom ((HomologicalComplex.cyclesMap left 1).hom z)
  let x := (C.iCycles 1).hom z
  have hx : (C.d 1 2).hom x = 0 := ConcreteCategory.congr_hom (C.iCycles_d 1 2) z
  let c := (chartChangeCorrection U P V l r hl hr).hom x
  apply AbelianDeformMorphism.homologyπ_eq_of_sub_d B (-c)
  have hleft := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i left 1) z
  have hright := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i right 1) z
  change (B.iCycles 1).hom ((HomologicalComplex.cyclesMap left 1).hom z) = (left.f 1).hom x at hleft
  change (B.iCycles 1).hom ((HomologicalComplex.cyclesMap right 1).hom z) = (right.f 1).hom x at hright
  rw [hleft, hright, map_neg, sub_neg_eq_add]
  have hsub : (right.f 1).hom x - (left.f 1).hom x = (B.d 0 1).hom c :=
    chartRefinementCochainMap_sub U P V l r hl hr x hx
  linear_combination (norm := abel) hsub

end ChartChange

#print axioms chartChangeCorrection_d_apply
#print axioms chartRefinementCochainMap_homologyMap_eq

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
