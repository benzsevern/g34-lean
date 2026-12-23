module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicZeroCoboundary
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedExponentialSequence

@[expose] public section

/-! Actual rational singular one-cochains of holomorphic units via local normalized logarithms. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The local logarithmic zero-cochain coboundary descends along the actual normalized exponential.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
def unitRationalOneSheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing ⟶
      singularCochainSheaf ℚ (TopCat.of (ComplexPoint X)) 1 := by
  letI := exponential_epi X
  exact (checked_exponentialSequence X).exact.desc
    (holomorphicRationalZeroSheaf X ≫ singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 0)
    (integerInclusion_holomorphicZero_coboundary X)

/-- Exponentiating a literal logarithm retains its actual rational zero-cochain coboundary.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31. -/
theorem exponential_unitRationalOne (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    exponential X ≫ unitRationalOneSheaf X = holomorphicRationalZeroSheaf X ≫
      singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 0 := by
  letI := exponential_epi X
  exact (checked_exponentialSequence X).exact.g_desc _ _

#print axioms unitRationalOneSheaf
#print axioms exponential_unitRationalOne
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
