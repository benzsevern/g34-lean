module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorZeroNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorToZeroProduct

@[expose] public section

/-! # Multiplication of actual tensor classes after zero cutoff inclusion
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Multiplication of the actual tensor class depends on the images of its factors in the zero cutoff. -/
theorem filteredHolomorphicDeRhamTensorBilinear_mul_toZero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q n m : ℕ)
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X p q)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorBilinear X (dim X.left) p q n m α β) =
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorBilinear X (dim X.left) 0 0 n m
        (hypercohomologyMap X (filteredHolomorphicDeRhamCutoffToZeroInt X (dim X.left) p) (n : ℤ) α)
        (hypercohomologyMap X (filteredHolomorphicDeRhamCutoffToZeroInt X (dim X.left) q) (m : ℤ) β)) := by
  have h := congrArg
    (hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0) ((n + m : ℕ) : ℤ))
    (filteredHolomorphicDeRhamTensorBilinear_toZero X (dim X.left) p q n m α β)
  rw [← hypercohomologyMap_comp_apply, filteredHolomorphicDeRhamTensorToZero_product] at h
  exact h

end HodgeLean.Foundations.Motives
