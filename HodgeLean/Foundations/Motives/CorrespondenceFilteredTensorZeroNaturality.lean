module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffToZeroMaps
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorSourceNaturality

@[expose] public section

/-! # Tensor classes under the canonical maps to zero cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor class at zero cutoff is the image of the original actual filtered tensor class. -/
theorem filteredHolomorphicDeRhamTensorBilinear_toZero
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorToZeroInt X d p q) ((n + m : ℕ) : ℤ)
      (filteredHolomorphicDeRhamTensorBilinear X d p q n m α β) =
    filteredHolomorphicDeRhamTensorBilinear X d 0 0 n m
      (hypercohomologyMap X (filteredHolomorphicDeRhamCutoffToZeroInt X d p) (n : ℤ) α)
      (hypercohomologyMap X (filteredHolomorphicDeRhamCutoffToZeroInt X d q) (m : ℤ) β) :=
  filteredHolomorphicDeRhamTensorBilinear_source_naturality X d p q 0 0 n m
    (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) p)
    (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) q) α β

end HodgeLean.Foundations.Motives
