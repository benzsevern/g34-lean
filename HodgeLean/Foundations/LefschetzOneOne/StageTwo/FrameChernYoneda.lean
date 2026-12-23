module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardExtensionValue
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedChernBoundary

@[expose] public section

/-! The Yoneda product computing the checked normalized Chern boundary. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The normalized Chern boundary of a frame class is its product with the exponential extension.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Weibel, §3.4. -/
theorem checkedChern_frame_yoneda (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : AnalyticLine X) (F : FrameExtension L) :
    checkedIntegralChernClass X (framePicardMap X (analyticLineClass X L)) =
      F.picardClass.comp (ShortComplex.ShortExact.extClass.{0} (checked_exponentialSequence X)) rfl := by
  change -(Sheaf.H.δ.{0} (checked_exponentialSequence X) 1 2 rfl
    (framePicardMap X (analyticLineClass X L))) = _
  rw [framePicardMap_eq_neg_extension X L F, map_neg, neg_neg]
  rfl

#print axioms checkedChern_frame_yoneda
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
