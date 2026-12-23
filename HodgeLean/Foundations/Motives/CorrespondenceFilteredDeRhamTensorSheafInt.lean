module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafProduct

@[expose] public section

/-! # The actual integer-indexed filtered holomorphic tensor source
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual filtered tensor source, sheafified and extended by zero to integer degrees. -/
def filteredHolomorphicDeRhamTensorSheafComplexInt (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) ℤ :=
  ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
    (filteredHolomorphicDeRhamTensorPresheafComplex X d p q)).extend ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
