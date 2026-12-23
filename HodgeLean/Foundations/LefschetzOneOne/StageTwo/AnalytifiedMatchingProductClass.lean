module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedCocycleProduct
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.MatchingPicardProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The specified class of the actual analytified algebraic product is the sum of the two specified classes.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem framePicardMap_analytified_product (c d : Curves.Picard.LineBundles.Cocycle X.left) :
    framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (Curves.Picard.LineBundles.Matching.line (c.product d)))) =
    framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (Curves.Picard.LineBundles.Matching.line c))) +
    framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (Curves.Picard.LineBundles.Matching.line d))) := by
  refine (framePicardMap_analytified_matching X (c.product d)).trans ?_
  refine (congrArg (fun t => framePicardMap X (analyticLineClass X (Matching.line t)))
    (analytifiedCocycle_product X c d)).trans ?_
  exact (framePicardMap_matching_product (analytifiedCocycle X c) (analytifiedCocycle X d)).trans
    (congrArg₂ (· + ·) (framePicardMap_analytified_matching X c).symm
      (framePicardMap_analytified_matching X d).symm)

#print axioms framePicardMap_analytified_product
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
