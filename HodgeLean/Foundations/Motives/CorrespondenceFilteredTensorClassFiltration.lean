module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorClass
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamProductFiltration

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Actual multiplication of the constructed filtered tensor class lands in the summed Hodge filtration. -/
theorem filteredHolomorphicDeRhamTensorClass_mul_mem_hodgeFiltration
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q n m : ℕ)
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X p q)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorClass X (dim X.left) p q n m α β) ∈
    hodgeFiltrationComplexSubmodule X ((p + q : ℕ) : ℤ) ((n + m : ℕ) : ℤ) :=
  filteredHolomorphicDeRhamTensorProduct_mem_hodgeFiltration X p q ((n + m : ℕ) : ℤ)
    (filteredHolomorphicDeRhamTensorClass X (dim X.left) p q n m α β)

end HodgeLean.Foundations.Motives
