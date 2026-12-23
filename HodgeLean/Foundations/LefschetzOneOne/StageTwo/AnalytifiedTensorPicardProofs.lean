module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierSumAnalyticTransport
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingProductClass

@[expose] public section

/-! The specified frame classes of actual analytified tensor lines.
-/
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

theorem framePicardMap_analytified_tensor_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L M : Line X.left) :
    framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X (L.tensor M))) =
      framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)) +
        framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X M)) := by
  have transport (A B : Line X.left) (e : A.module ≅ B.module) :
      framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X A)) =
        framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X B)) :=
    congrArg (framePicardMap X) (Quotient.sound ⟨(analytifyModules X).mapIso e⟩)
  refine (transport (L.tensor M)
    (Matching.line (L.frameCover.cocycle.product M.frameCover.cocycle))
    (tensorMatchingIso L M)).trans ?_
  exact (AnalyticDescent.framePicardMap_analytified_product X
    L.frameCover.cocycle M.frameCover.cocycle).trans
      (congrArg₂ (· + ·)
        (transport L (Matching.line L.frameCover.cocycle) L.frameCover.matchingIso).symm
        (transport M (Matching.line M.frameCover.cocycle) M.frameCover.matchingIso).symm)

#print axioms framePicardMap_analytified_tensor_aux

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
