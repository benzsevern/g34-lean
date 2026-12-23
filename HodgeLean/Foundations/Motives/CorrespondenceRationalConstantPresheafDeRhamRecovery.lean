module

public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafToDeRham
public import HodgeLean.Foundations.Motives.CorrespondenceFieldConstantPresheafRecovery

@[expose] public section

/-! # Recovery of the retained rational de Rham cohomology map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual rational source map recovers the retained field-to-de Rham map on cohomology. -/
theorem rationalConstantPresheafToDeRham_recovery (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n : ℕ) (a : H^n(X; ℚ)) :
    hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X) (n : ℤ)
      (fieldConstantPresheafHypercohomologyEquiv X ℚ n a) = fieldToDeRhamCohomology ℚ X n a := by
  let e := (constantPresheafSheafComplexIsoInt X ℚ).hom
  let f := fieldToHolomorphicDeRhamComplexInt ℚ X
  let c := fieldConstantPresheafHypercohomologyEquiv X ℚ n a
  exact (hypercohomologyMap_comp_apply X e f (n : ℤ) c).trans
    (congrArg (hypercohomologyMap X f (n : ℤ))
      (fieldConstantPresheafHypercohomologyEquiv_recovery X ℚ n a))

end HodgeLean.Foundations.Motives
