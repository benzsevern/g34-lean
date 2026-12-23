module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierDivisorLineTensor
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLines

@[expose] public section

/-! Actual module representatives of Cartier sums under the specified frame class map. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Any analytic representative of the sum presentation has the frame class of the analytified literal tensor line.
Source: Hartshorne, Algebraic Geometry, II.6, Proposition 6.13; divisorLine_addIso; module-isomorphism quotient. -/
theorem framePicardMap_cartierSum_tensor (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsLocallyNoetherian X.left]
    (P Q : CartierPresentation X.left) (A : AnalyticLine X)
    (hA : Nonempty ((analytifyModules X).obj (divisorLine (P.add Q)).module ≅ A.module)) :
    framePicardMap X (analyticLineClass X A) =
      framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X
        ((divisorLine P).tensor (divisorLine Q)))) := by
  obtain ⟨eA⟩ := hA
  apply congrArg (framePicardMap X)
  exact Quotient.sound ⟨eA.symm ≪≫ (analytifyModules X).mapIso (divisorLine_addIso P Q).symm⟩

#print axioms framePicardMap_cartierSum_tensor
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
