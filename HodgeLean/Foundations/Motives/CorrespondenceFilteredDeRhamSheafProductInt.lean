module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorToFullInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafSupport
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedTruncationLiftInclusion

@[expose] public section

/-! # Actual multiplication into the original Hodge-filtered integer complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Actual multiplication from the two cutoff factors lands in the literal summed Hodge cutoff. -/
def filteredHolomorphicDeRhamSheafComplexProductInt (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamTensorSheafComplexInt X (dim X.left) p q ⟶
      hodgeFilteredDeRhamComplex X ((p + q : ℕ) : ℤ) :=
  supportedStupidTruncLift
    (filteredHolomorphicDeRhamTensorSheafComplexInt X (dim X.left) p q) Ω•(X)
    (ComplexShape.embeddingUpIntGE ((p + q : ℕ) : ℤ))
    (filteredHolomorphicDeRhamTensorSheafToFullInt X p q)

end HodgeLean.Foundations.Motives
