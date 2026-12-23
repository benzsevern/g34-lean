module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ProductMatchingBaerExtension
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionFrame
public import HodgeLean.Foundations.LefschetzOneOne.Sequence

/-! Addition of the specified frame classes for actual product matching modules. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Multiplication of actual holomorphic cocycles adds their specified frame Picard classes.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4, Baer addition. -/
theorem framePicardMap_matching_product (c d : Cocycle X) :
    framePicardMap X (analyticLineClass X (Matching.line (c.product d))) =
      framePicardMap X (analyticLineClass X (Matching.line c)) +
        framePicardMap X (analyticLineClass X (Matching.line d)) := by
  rw [framePicardMap_eq_neg_extension X (Matching.line c) (SplitFrame.extension _),
    framePicardMap_eq_neg_extension X (Matching.line d) (SplitFrame.extension _)]
  have h := CocycleExtension.framePicardMap_eq (ProductBaer.cocycleExtension c d)
  change framePicardMap X (analyticLineClass X (Matching.line (c.product d))) =
    -ShortComplex.ShortExact.extClass.{0}
      (analyticBaerSequence_shortExact (Matching.line c) (Matching.line d)) at h
  exact h.trans
    ((congrArg Neg.neg (analyticBaerSequence_extClass (Matching.line c) (Matching.line d))).trans
      (neg_add _ _))

/-- The fixed rational Chern map adds on actual product matching modules.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Voisin I, Theorem 11.31. -/
theorem rationalChernClass_matching_product (c d : Cocycle X) :
    rationalChernClass X (framePicardMap X (analyticLineClass X (Matching.line (c.product d)))) =
      rationalChernClass X (framePicardMap X (analyticLineClass X (Matching.line c))) +
        rationalChernClass X (framePicardMap X (analyticLineClass X (Matching.line d))) := by
  rw [framePicardMap_matching_product, map_add]

#print axioms rationalChernClass_matching_product
#print axioms framePicardMap_matching_product
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
