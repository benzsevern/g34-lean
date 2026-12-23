module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafProductInt

@[expose] public section

/-! # Actual integer filtered multiplication and its original inclusion
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The literal Hodge-cutoff inclusion recovers actual multiplication from integer tensor cutoffs. -/
theorem filteredHolomorphicDeRhamSheafComplexProductInt_inclusion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamSheafComplexProductInt X p q ≫
        hodgeFilteredDeRhamInclusion X ((p + q : ℕ) : ℤ) =
      filteredHolomorphicDeRhamTensorSheafToFullInt X p q :=
  supportedStupidTruncLift_inclusion
    (filteredHolomorphicDeRhamTensorSheafComplexInt X (dim X.left) p q) Ω•(X)
    (ComplexShape.embeddingUpIntGE ((p + q : ℕ) : ℤ))
    (filteredHolomorphicDeRhamTensorSheafToFullInt X p q)

end HodgeLean.Foundations.Motives
