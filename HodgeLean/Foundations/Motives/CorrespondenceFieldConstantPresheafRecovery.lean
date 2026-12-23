module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldConstantPresheafHypercohomology

@[expose] public section

/-! # Recovery under the actual constant-complex identification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual constant-complex identification recovers the retained constant-sheaf hypercohomology class. -/
theorem fieldConstantPresheafHypercohomologyEquiv_recovery
    (X : Over (Spec ↧ℂ)) (R : Type) [Field R] (n : ℕ) (a : H^n(X; R)) :
    hypercohomologyMap X (constantPresheafSheafComplexIsoInt X R).hom (n : ℤ)
      (fieldConstantPresheafHypercohomologyEquiv X R n a) =
      (hypercohomologyAddEquivConstantCohomology R X n).symm a :=
  (hypercohomologyQuasiIsoLinearEquiv X (constantPresheafSheafComplexIsoInt X R).hom
    (n : ℤ)).apply_symm_apply _

end HodgeLean.Foundations.Motives
