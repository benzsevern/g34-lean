module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedTensorPicardProofs

@[expose] public section

/-! The specified frame classes of actual analytified tensor lines.
-/
noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Tensoring two algebraic lines adds the frame classes of their actual analytifications.
Source: E5 tensor comparison.
-/
theorem framePicardMap_analytified_tensor (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L M : Line X.left) :
    framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X (L.tensor M))) =
      framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)) +
        framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X M)) :=
  framePicardMap_analytified_tensor_aux X L M

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) :
    framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X (L.tensor L))) =
      framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)) +
        framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)) :=
  framePicardMap_analytified_tensor X L L

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
