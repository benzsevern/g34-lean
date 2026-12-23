module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ProductMatchingBaerLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CocycleExtensionData

/-! The actual Baer extension carries the product matching cocycle. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.ProductBaer
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The actual Baer sequence and its canonical chart generators retain exactly the product transition functions.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def cocycleExtension (c d : Cocycle X) : CocycleExtension (c.product d) where
  middle := (analyticBaerSequence (Matching.line c) (Matching.line d)).X₂
  inclusion := (analyticBaerSequence (Matching.line c) (Matching.line d)).f
  projection := (analyticBaerSequence (Matching.line c) (Matching.line d)).g
  zero := (analyticBaerSequence (Matching.line c) (Matching.line d)).zero
  exact := analyticBaerSequence_shortExact (Matching.line c) (Matching.line d)
  lift := chartLift c d
  lift_projection := chartLift_projection c d
  overlap := chartLift_sub c d

#print axioms cocycleExtension
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent.ProductBaer
