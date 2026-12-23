module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierMarkedAbelComparison
public import HodgeLean.Foundations.GeometricIntegralityC
public import HodgeLean.Foundations.SegreProjective

/-!
# The Schoen adaptation route: generic composition of the unit statements

* `supplier_abelMapSpec_of_marked`: the G5 inputs (Abel square and primitive range) give the
  Abel-map hypotheses of `supplier_retained_primitive_algebraic_of_transfer`, through
  `supplier_primitive_lift_on_tower` and `supplier_abel_pullback_of_primitive_lift`.
* `supplier_htransfer_of_units`: the T14 and U17 applications (L4b, L5a-b), generic 6a and 6b
  (L4c, L5c) and the form bridge (L6) give `htransfer`, by cases on the number of blow-ups.
* `supplier_cyc_algebraic_of_units`: Corollary 3.1 on the factor (`cyc_Algebraic`) from the
  G5 inputs and the unit statements, through `supplier_retained_primitive_algebraic_of_transfer`.

Implications from the named unit statements; they are not evidence that the units hold.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY

set_option maxRecDepth 4000 in
/-- The G5 inputs give the Abel-map hypotheses of
`supplier_retained_primitive_algebraic_of_transfer`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Lemma 4.3; Schoen, Compositio Math. 65 (1988),
Remark 1.4; `supplier_primitive_lift_on_tower`, `supplier_abel_pullback_of_primitive_lift`. -/
theorem supplier_abelMapSpec_of_marked
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC : Over (Spec ↧ℂ)) [GrpObj JC] [IsIntegral JC.left] [Smooth JC.hom]
    [IsProjective JC.hom] (π : JC ⟶ A) [IsMonHom π]
    (hπ : Function.Injective (homPullback π 1))
    (Sq : SupplierMarkedAbelSquare R JC)
    (Pr : SupplierMarkedPrimitiveRange R A coords JC Sq.jC π) :
    ∃ f : R.Y ⟶ A, SupplierAbelMapSpec R A coords f := by
  letI := Sq.grpY
  letI := Sq.integralJY
  letI := Sq.smoothJY
  letI := Sq.projectiveJY
  letI := Sq.monHom
  obtain ⟨E, hLift, hAction⟩ :=
    SupplierDeterminant.supplier_primitive_lift_on_tower R k A coords JC Sq.jC π
      Sq.bijective_jC hπ Sq.injective_qC Pr.deck Pr.hInvariant Pr.hDeck Pr.hPrimitive
      Pr.hScalar
  obtain ⟨_, f, _, _, hf, himage, hscalar⟩ :=
    SupplierDeterminant.supplier_abel_pullback_of_primitive_lift R k A coords JC Sq.JY Sq.jC
      Sq.jY Sq.qJ π Sq.square Sq.bijective_jC.1 Sq.bijective_jY E hLift hAction
  exact ⟨f, hf, himage, hscalar⟩

/-- The T14 and U17 applications, generic 6a and 6b and the form bridge give `htransfer` on every
tower, by cases on the number `r` of blow-ups.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 and `lem:schoenR` (lines 248-264); G32 v1.0.1 `selectedAlternative_hS`. -/
theorem supplier_htransfer_of_units
    (hL4b : SupplierChartPositiveExportsOfTower) (hL4c : SupplierChartTowerCurveCycles)
    (hL5ab : SupplierChartZeroExportsOfTower) (hL5c : SupplierChartZeroCurveCycles)
    (hL6 : SupplierHTransferOfInvariantPrimitive)
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hf : SupplierAbelMapSpec R A coords f) :
    SupplierHTransfer R k := by
  apply hL6 R k hk hdegree
  by_cases hr : R.r = 0
  · exact hL5c R k hk hdegree A coords f hexp hgenus hf hr (hL5ab R k hk hdegree A coords f hexp hgenus hf hr)
  · have hr' : 0 < R.r := Nat.pos_of_ne_zero hr
    exact hL4c R k hk hdegree A coords f hexp hgenus hf hr' (hL4b R k hk hdegree A coords f hexp hgenus hf hr')

set_option maxRecDepth 4000 in
/-- Corollary 3.1 on the factor: the unit statements and the G5 inputs give `cyc_Algebraic`.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0, Remark 1.4 and Corollary 3.1; G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4; `supplier_retained_primitive_algebraic_of_transfer`. -/
theorem supplier_cyc_algebraic_of_units
    (hL4b : SupplierChartPositiveExportsOfTower) (hL4c : SupplierChartTowerCurveCycles)
    (hL5ab : SupplierChartZeroExportsOfTower) (hL5c : SupplierChartZeroCurveCycles)
    (hL6 : SupplierHTransferOfInvariantPrimitive)
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC : Over (Spec ↧ℂ)) [GrpObj JC] [IsIntegral JC.left] [Smooth JC.hom]
    [IsProjective JC.hom] (π : JC ⟶ A) [IsMonHom π]
    (hπ : Function.Injective (homPullback π 1))
    (Sq : SupplierMarkedAbelSquare R JC)
    (Pr : SupplierMarkedPrimitiveRange R A coords JC Sq.jC π)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k) :
    cyc_Algebraic (cupProductOf A) coords := by
  haveI : IsIntegral (g3_power R.Y (h + 1)).left := spec_g3b_isIntegral_power R.Y (h + 1)
  haveI : Smooth (g3_power R.Y (h + 1)).hom := spec_g3_smooth_power R.Y (h + 1)
  haveI : IsProjective (g3_power R.Y (h + 1)).hom := spec_g3c_isProjective_power R.Y (h + 1)
  obtain ⟨f, hf⟩ := supplier_abelMapSpec_of_marked R k A coords JC π hπ Sq Pr
  exact SupplierDeterminant.supplier_retained_primitive_algebraic_of_transfer R k hk hdegree A
    coords f hf.1 hf.2.1 hf.2.2
    (supplier_htransfer_of_units hL4b hL4c hL5ab hL5c hL6 R k hk hdegree A coords f hexp hgenus hf)

#print axioms supplier_abelMapSpec_of_marked
#print axioms supplier_htransfer_of_units
#print axioms supplier_cyc_algebraic_of_units

end HodgeLean.Foundations.Program.SupplierSchoenRoute
