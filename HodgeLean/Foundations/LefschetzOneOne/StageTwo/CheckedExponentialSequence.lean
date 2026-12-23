module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialKernelEpimorphism
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerInclusionMonomorphism
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialEpimorphism
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-! Exactness constructed for the fixed normalized exponential sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed integer inclusion and normalized exponential form a short exact sequence.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem checked_exponentialSequence (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (ShortComplex.mk (integerInclusion X) (exponential X)
      (integerInclusion_exponential_zero X)).ShortExact := by
  haveI := integerInclusion_mono X
  haveI := exponential_epi X
  refine ShortComplex.ShortExact.mk' ?_ (integerInclusion_mono X) (exponential_epi X)
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  exact exponentialKernelLift_epi X

#print axioms checked_exponentialSequence
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
