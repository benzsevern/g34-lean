module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedProductTransition

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluation carries the literal algebraic product cocycle to the analytic product cocycle.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem analytifiedCocycle_product (c d : Curves.Picard.LineBundles.Cocycle X.left) :
    analytifiedCocycle X (c.product d) =
      (analytifiedCocycle X c).product (analytifiedCocycle X d) := by
  have hv := analytifiedProductTransition X c d
  unfold analytifiedCocycle Cocycle.product
  congr 1
  funext i j V hi hj
  exact hv i j V hi hj

#print axioms analytifiedCocycle_product
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
