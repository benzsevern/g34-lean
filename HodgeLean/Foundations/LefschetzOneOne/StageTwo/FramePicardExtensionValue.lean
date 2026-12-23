module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs

@[expose] public section

/-! Evaluation of the specified frame Picard map using any prescribed frame extension. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified sign is retained when the frame extension is replaced by any actual representative.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem framePicardMap_eq_neg_extension (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : AnalyticLine X) (F : FrameExtension L) :
    framePicardMap X (analyticLineClass X L) = -F.picardClass := by
  change -(Classical.choice (frameExtension_exists_aux L)).picardClass = -F.picardClass
  exact congrArg Neg.neg (frameExtension_class_invariant_aux _ F ⟨Iso.refl _⟩)

#print axioms framePicardMap_eq_neg_extension
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
