module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafProductIntInclusion

@[expose] public section

/-! # The actual Hodge filtration on the image of tensor-cutoff multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Hypercohomology classes from the actual tensor-cutoff source multiply into the summed Hodge filtration. -/
theorem filteredHolomorphicDeRhamTensorProduct_mem_hodgeFiltration
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (p q : ℕ) (n : ℤ)
    (α : ℍ^n(X; filteredHolomorphicDeRhamTensorSheafComplexInt X (dim X.left) p q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X p q) n α ∈
      hodgeFiltrationComplexSubmodule X ((p + q : ℕ) : ℤ) n := by
  refine ⟨hypercohomologyMap X (filteredHolomorphicDeRhamSheafComplexProductInt X p q) n α, ?_⟩
  change hypercohomologyMap X (hodgeFilteredDeRhamInclusion X ((p + q : ℕ) : ℤ)) n
      (hypercohomologyMap X (filteredHolomorphicDeRhamSheafComplexProductInt X p q) n α) = _
  rw [← hypercohomologyMap_comp_apply,
    filteredHolomorphicDeRhamSheafComplexProductInt_inclusion X p q]

end HodgeLean.Foundations.Motives
