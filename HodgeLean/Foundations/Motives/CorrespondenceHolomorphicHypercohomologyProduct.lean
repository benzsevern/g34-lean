module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffZeroIso
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorToFullInt

@[expose] public section

/-! # Hypercohomology multiplication from the actual holomorphic tensor product

The factors are identified with their actual zero cutoffs, tensored through
injective replacements, then mapped by the existing holomorphic multiplication.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Multiplication on full de Rham hypercohomology obtained from the actual holomorphic tensor complex. -/
def holomorphicHypercohomologyProduct (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n m : ℕ) :
    ℍ^(n : ℤ)(X; Ω•(X)) →ₗ[ℤ] ℍ^(m : ℤ)(X; Ω•(X)) →ₗ[ℤ] ℍ^((n + m : ℕ) : ℤ)(X; Ω•(X)) := by
  letI := filteredHolomorphicDeRhamSheafToFullInt_zero_isIso X
  exact ((filteredHolomorphicDeRhamTensorBilinear X (dim X.left) 0 0 n m).compl₁₂
    (hypercohomologyMap X (inv (filteredHolomorphicDeRhamSheafToFullInt X 0)) (n : ℤ)).toIntLinearMap
    (hypercohomologyMap X (inv (filteredHolomorphicDeRhamSheafToFullInt X 0)) (m : ℤ)).toIntLinearMap).compr₂
      (hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0)
        ((n + m : ℕ) : ℤ)).toIntLinearMap

end HodgeLean.Foundations.Motives
