module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafInt
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationProduct

@[expose] public section

/-! # Actual multiplication from integer tensor cutoffs into the full de Rham complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Actual multiplication after the two cutoff inclusions, with codomain the original integer complex. -/
def filteredHolomorphicDeRhamTensorSheafToFullInt (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamTensorSheafComplexInt X (dim X.left) p q ⟶ Ω•(X) :=
  HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (filteredHolomorphicDeRhamTensorPresheafInclusion X (dim X.left) p q) ≫
      holomorphicDeRhamSheafificationProduct X (dim X.left))
    ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
