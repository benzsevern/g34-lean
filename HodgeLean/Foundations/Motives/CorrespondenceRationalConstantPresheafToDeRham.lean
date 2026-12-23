module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSheafComplexIsoInt

@[expose] public section

/-! # The actual rational constant-presheaf map to de Rham forms
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The retained rational constant-to-forms map with its actual constant-presheaf source. -/
def rationalConstantPresheafToDeRhamComplexInt (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] :
    (((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℚ))).extend
        ComplexShape.embeddingUpNat) ⟶ Ω•(X) :=
  (constantPresheafSheafComplexIsoInt X ℚ).hom ≫ fieldToHolomorphicDeRhamComplexInt ℚ X

end HodgeLean.Foundations.Motives
