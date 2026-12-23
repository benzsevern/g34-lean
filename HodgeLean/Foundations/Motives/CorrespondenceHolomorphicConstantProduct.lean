module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamConstantProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductRestriction

@[expose] public section

/-! # Multiplication of actual constant holomorphic zero-forms
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- Multiplication of the actual quotient zero-forms preserves complex constant multiplication. -/
theorem holomorphicFormProduct_constants (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (a b : ℂ) :
    holomorphicFormProduct X d U 0 0 (holomorphicFormOfConstant X d U a)
      (holomorphicFormOfConstant X d U b) = holomorphicFormOfConstant X d U (a * b) := by
  change holomorphicFormProduct X d U 0 0
    (Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ (OpenHolomorphicFunctions X d U) a))
    (Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ (OpenHolomorphicFunctions X d U) b)) =
    Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ (OpenHolomorphicFunctions X d U) (a * b))
  rw [holomorphicFormProduct_mk, deRhamFormProduct_constants]

end HodgeLean.Foundations.Motives
