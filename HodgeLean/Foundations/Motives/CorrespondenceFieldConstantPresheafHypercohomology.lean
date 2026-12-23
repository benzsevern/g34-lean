module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSheafComplexIsoInt

@[expose] public section

/-! # The actual constant-presheaf hypercohomology model of field cohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Identify field cohomology with hypercohomology of the actual sheafified constant presheaf complex. -/
def fieldConstantPresheafHypercohomologyEquiv (X : Over (Spec ↧ℂ)) (R : Type) [Field R] (n : ℕ) :
    H^n(X; R) ≃+
      ℍ^(n : ℤ)(X; (((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))).extend
          ComplexShape.embeddingUpNat)) :=
  (hypercohomologyAddEquivConstantCohomology R X n).symm.trans
    (hypercohomologyQuasiIsoLinearEquiv X (constantPresheafSheafComplexIsoInt X R).hom (n : ℤ)).symm.toAddEquiv

end HodgeLean.Foundations.Motives
