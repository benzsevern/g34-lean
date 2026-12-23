module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingIso
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The prescribed analytification and evaluated matching line determine the same specified frame class.
Source: Serre, GAGA, §2, analytification of locally free sheaves. -/
theorem framePicardMap_analytified_matching (c : Curves.Picard.LineBundles.Cocycle X.left) :
    framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (Curves.Picard.LineBundles.Matching.line c))) =
    framePicardMap X (analyticLineClass X (Matching.line (analytifiedCocycle X c))) := by
  apply congrArg (framePicardMap X)
  letI : IsIso (analytifiedMatchingHom X c) := analytifiedMatchingHom_isIso X c
  let e := asIso (analytifiedMatchingHom X c)
  exact Quotient.sound ⟨e⟩

#print axioms framePicardMap_analytified_matching
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
