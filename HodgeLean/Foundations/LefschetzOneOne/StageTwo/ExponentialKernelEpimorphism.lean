module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialKernelLift

@[expose] public section

/-! Local integer lifts give an epimorphism onto the actual exponential kernel. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Every actual exponential kernel section locally comes from the fixed integer inclusion.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem exponentialKernelLift_epi (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : Epi (exponentialKernelLift X) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (exponentialKernelLift X)).mp
  exact exponentialKernelLift_locallySurjective X

#print axioms exponentialKernelLift_epi
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
