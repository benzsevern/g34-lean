module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRationalZeroSheaf

@[expose] public section

/-! The actual holomorphic zero-cochain coboundary vanishes on the fixed integral inclusion. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Literal integer constants have zero rational singular coboundary under the holomorphic comparison.
Source: Bredon, Sheaf Theory, second edition, III.1; Voisin I, Theorem 11.30. -/
theorem integerInclusion_holomorphicZero_coboundary (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    integerInclusion X ≫ (holomorphicRationalZeroSheaf X ≫
      singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 0) = 0 := by
  rw [← Category.assoc, integerInclusion_holomorphicZero_square, Category.assoc,
    constantsToSingularCochainZeroSheaf_comp_coboundary, Limits.comp_zero]

#print axioms integerInclusion_holomorphicZero_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
