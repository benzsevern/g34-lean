module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamHodgeHypercohomology
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamHodgeCutoffInclusion

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual cutoff hypercohomology equivalence preserves the literal inclusion image. -/
theorem filteredHolomorphicDeRhamHodgeHypercohomologyEquiv_inclusion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) (n : ℤ)
    (α : ℍ^n(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p)) :
    hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (p : ℤ)) n
      (filteredHolomorphicDeRhamHodgeHypercohomologyEquiv X p n α) =
    hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X p) n α := by
  change hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (p : ℤ)) n
      (hypercohomologyMap X (filteredHolomorphicDeRhamSheafComplexIntIsoHodge X p).hom n α) = _
  rw [← hypercohomologyMap_comp_apply, filteredHolomorphicDeRhamSheafComplexIntIsoHodge_inclusion]

end HodgeLean.Foundations.Motives
