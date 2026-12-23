module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtensionBaerSum
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardExtensionValue
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ReconstructionExtension

/-! Actual sheaf extensions for addition of analytic line classes. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The fiber product and kernel pushout of the two actual prescribed frame extensions.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4, Baer addition. -/
def analyticBaerSequence (L M : AnalyticLine X) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) :=
  extensionBaerSum (SplitFrame.extension L).inclusion (SplitFrame.extension L).projection
    (SplitFrame.extension L).zero (SplitFrame.extension M).inclusion
      (SplitFrame.extension M).projection (SplitFrame.extension M).zero

/-- The prescribed analytic Baer sequence is short exact.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem analyticBaerSequence_shortExact (L M : AnalyticLine X) :
    (analyticBaerSequence L M).ShortExact :=
  extensionBaerSum_shortExact _ _ _ _ _ _ (SplitFrame.extension L).exact
    (SplitFrame.extension M).exact

/-- The actual analytic Baer sequence has the sum of the two prescribed extension classes.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4, Baer addition. -/
theorem analyticBaerSequence_extClass (L M : AnalyticLine X) :
    ShortComplex.ShortExact.extClass.{0} (analyticBaerSequence_shortExact L M) =
      (SplitFrame.extension L).picardClass + (SplitFrame.extension M).picardClass :=
  extensionBaerSum_extClass.{0} _ _ _ _ _ _ (SplitFrame.extension L).exact
    (SplitFrame.extension M).exact

#print axioms analyticBaerSequence_shortExact
#print axioms analyticBaerSequence_extClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
