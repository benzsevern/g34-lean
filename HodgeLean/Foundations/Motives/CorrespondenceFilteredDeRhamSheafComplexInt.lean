module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual filtered holomorphic presheaf complex, sheafified and extended to integer degrees. -/
def filteredHolomorphicDeRhamSheafComplexInt
    (X : Over (Spec ↧ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℤ :=
  ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
    (filteredHolomorphicDeRhamPresheafComplex X d p)).extend ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
