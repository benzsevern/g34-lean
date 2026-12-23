module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRationalZeroSheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedExponentialSequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularZeroQuotientSequence

@[expose] public section

/-! Normalized logarithmic unit classes in the actual rational zero-cochain quotient. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Normalized logarithms of a unit define a well-defined class modulo the rational constant sheaf.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
def unitRationalQuotient (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing ⟶
      (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).X₃ := by
  letI := exponential_epi X
  refine (checked_exponentialSequence X).exact.desc
    (holomorphicRationalZeroSheaf X ≫ (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).g) ?_
  rw [← Category.assoc, integerInclusion_holomorphicZero_square, Category.assoc]
  change _ ≫ (constantsToSingularCochainZeroSheaf ℚ (TopCat.of (ComplexPoint X)) ≫
    Limits.cokernel.π (constantsToSingularCochainZeroSheaf ℚ (TopCat.of (ComplexPoint X)))) = 0
  rw [Limits.cokernel.condition, Limits.comp_zero]

/-- Exponentiating an actual logarithm retains its zero-cochain class in the actual quotient. -/
theorem exponential_unitRationalQuotient (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    exponential X ≫ unitRationalQuotient X = holomorphicRationalZeroSheaf X ≫
      (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).g := by
  letI := exponential_epi X
  exact (checked_exponentialSequence X).exact.g_desc _ _

#print axioms unitRationalQuotient
#print axioms exponential_unitRationalQuotient
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
