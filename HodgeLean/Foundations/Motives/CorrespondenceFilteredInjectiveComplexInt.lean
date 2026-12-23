module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamInjectiveResolution
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The selected injective replacement of one filtered holomorphic complex in integer degrees. -/
def filteredHolomorphicDeRhamInjectiveComplexInt
    (X : Over (Spec ↧ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℤ :=
  (filteredHolomorphicDeRhamInjectiveResolution X d p).complex.extend ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
