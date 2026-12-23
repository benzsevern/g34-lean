module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorZeroMultiplication
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffToZeroRecovery

@[expose] public section

/-! # Evaluation of holomorphic multiplication on actual cutoff images
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- On actual cutoff images, full hypercohomology multiplication is the original filtered tensor multiplication. -/
theorem holomorphicHypercohomologyProduct_cutoff_images
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q n m : ℕ)
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) q)) :
    holomorphicHypercohomologyProduct X n m
      (hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X p) (n : ℤ) α)
      (hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X q) (m : ℤ) β) =
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X p q) ((n + m : ℕ) : ℤ)
      (filteredHolomorphicDeRhamTensorBilinear X (dim X.left) p q n m α β) := by
  letI := filteredHolomorphicDeRhamSheafToFullInt_zero_isIso X
  change hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorBilinear X (dim X.left) 0 0 n m
        (hypercohomologyMap X (inv (filteredHolomorphicDeRhamSheafToFullInt X 0)) (n : ℤ)
          (hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X p) (n : ℤ) α))
        (hypercohomologyMap X (inv (filteredHolomorphicDeRhamSheafToFullInt X 0)) (m : ℤ)
          (hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X q) (m : ℤ) β))) = _
  rw [filteredHolomorphicDeRhamCutoffToZero_hypercohomology,
    filteredHolomorphicDeRhamCutoffToZero_hypercohomology]
  exact (filteredHolomorphicDeRhamTensorBilinear_mul_toZero X p q n m α β).symm

end HodgeLean.Foundations.Motives
