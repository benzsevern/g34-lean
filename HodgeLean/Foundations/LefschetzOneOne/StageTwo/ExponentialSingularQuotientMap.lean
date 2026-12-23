module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitRationalQuotient

@[expose] public section

/-! A literal morphism from the normalized exponential sequence to the rational singular quotient. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The integer coefficient map, actual zero-cochain comparison and local logarithmic quotient form a sequence morphism.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
def exponentialToSingularQuotient (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    ShortComplex.mk (integerInclusion X) (exponential X) (integerInclusion_exponential_zero X) ⟶
      singularZeroQuotientSequence (TopCat.of (ComplexPoint X)) where
  τ₁ := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))
  τ₂ := holomorphicRationalZeroSheaf X
  τ₃ := unitRationalQuotient X
  comm₁₂ := (integerInclusion_holomorphicZero_square X).symm
  comm₂₃ := (exponential_unitRationalQuotient X).symm

#print axioms exponentialToSingularQuotient
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
