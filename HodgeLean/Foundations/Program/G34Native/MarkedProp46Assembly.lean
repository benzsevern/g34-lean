module

public import HodgeLean.Foundations.Program.G34Native.SupplierMarkedPrimitiveTransfer
public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparison
public import HodgeLean.Foundations.Program.PrymSelectedProp46DescentInterfaces
public import HodgeLean.Papers.G34Family
public import HodgeLean.Papers.G34Supply

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

attribute [local instance] SupplierCyclicChartTower.integralY SupplierCyclicChartTower.smoothY
  SupplierCyclicChartTower.projectiveY

local notation "markedFamily" => markedPrintedGeometricPrymFamily.toPrymFamily

/-- Assemble the marked Proposition 4.6 premise from a fibrewise contraction
using retained cyclic determinant algebraicity supplied by signed products.
Source: G34 v1.5, Proposition 4.6 and Corollary 4.7; Schoen, Compositio Math. 65
(1988), Remark 1.4 and Corollary 3.1; Milne, Duke Math. J. 96 (1999), Theorem 3.2. -/
theorem markedPrintedGeometricPrymFamily_prop46_of_signed_products
    (hmarkedContraction : ∀ s : (markedFamily).S,
      (∀ {h : ℕ} {S : SupplierChartData PrintedReflectionGroup},
        let D := markedPrintedGeometricPrymFamily.cover s
        ∀ (R : SupplierCyclicChartTower D S h)
        (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
        [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
        [IsProjective (g3_power R.Y (h + 1)).hom]
        (A B : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
        [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
        [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
        (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
        (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
        (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
          (Polynomial.aeval (homPullback (R.a
            ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
              (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
        (hscalar : ∀ (u : S.H) v,
          homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
            homPullback f 1
              (cyc_scalar coords (SupplierDeterminant.supplier_fieldValue S u) v))
        (d p q t : ℕ) (hd : TopologicalSpace.dim B.left = d)
        (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
        (hcup : 2 * p + 2 * q = 2 * t) (htotal : 2 * t = 2 * k + 2 * d)
        (hproducts : ∀ x ∈ (cyc_classSpace (cupProductOf A) coords).baseChange ℂ,
          ∃ (z : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * p))
            (dual : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * q)) (a : ℂ),
            z ∈ (cfd_cycleSpan (A ⊗ B) p).baseChange ℂ ∧
            dual ∈ (cfd_cycleSpan (A ⊗ B) q).baseChange ℂ ∧ a ≠ 0 ∧
            ((cfd_projection A B d I (2 * k)).comp
            (HQ.castEquiv (A ⊗ B) htotal).toLinearMap).baseChange ℂ
              ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x),
        cyc_Algebraic (cupProductOf A) coords) →
      let P := (markedFamily).fiber s
      letI := (torusCohomology_cupProductOf P.X).finite
      g32p_wedgeClasses P.X P.W.Vs 8 ≤ (algebraicCycleClassSpan P.X 4).baseChange ℂ) :
    g34s_Prop46 markedFamily := by
  intro s
  refine g32h46_weilAlg_of_line_aux ((markedFamily).fiber s) 4
    (g34h_h10_eq_four markedFamily s).1 (hmarkedContraction s ?_)
  intro h S D R k hk hdegree _ _ _ A B _ _ _ _ _ _ _ _ _ _ coords f hf himage hscalar
    d p q t hd I hcup htotal hproducts
  have hprimitiveImage :=
    SupplierDeterminant.supplier_retained_primitive_image R k hk hdegree A coords f hf
      himage hscalar
  exact SupplierDeterminant.supplier_retained_primitive_algebraic_of_transfer
    R k hk hdegree A coords f hf himage hscalar
    (SupplierDeterminant.supplier_primitive_transfer_of_signed_products
      R k A B coords f hprimitiveImage.le d p q t hd I hcup htotal hproducts)

example :=
  g34s_fiber_alg markedFamily ∘ markedPrintedGeometricPrymFamily_prop46_of_signed_products

#print axioms markedPrintedGeometricPrymFamily_prop46_of_signed_products

end HodgeLean.Foundations.Program.G34Native
