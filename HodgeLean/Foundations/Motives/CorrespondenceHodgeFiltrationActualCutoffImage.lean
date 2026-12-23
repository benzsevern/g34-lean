module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamHodgeHypercohomologyInclusion

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Membership in the literal Hodge filtration is witnessed by a class on the actual sheafified form cutoff. -/
theorem mem_hodgeFiltrationComplexSubmodule_iff_actual_cutoff_image
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) (n : ℤ)
    (v : ℍ^n(X; Ω•(X))) :
    v ∈ hodgeFiltrationComplexSubmodule X (p : ℤ) n ↔
      ∃ α : ℍ^n(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p),
        hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X p) n α = v := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨(filteredHolomorphicDeRhamHodgeHypercohomologyEquiv X p n).symm β, ?_⟩
    rw [← filteredHolomorphicDeRhamHodgeHypercohomologyEquiv_inclusion,
      Equiv.apply_symm_apply]
    exact hβ
  · rintro ⟨α, hα⟩
    refine ⟨filteredHolomorphicDeRhamHodgeHypercohomologyEquiv X p n α, ?_⟩
    change hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (p : ℤ)) n
      (filteredHolomorphicDeRhamHodgeHypercohomologyEquiv X p n α) = v
    rw [filteredHolomorphicDeRhamHodgeHypercohomologyEquiv_inclusion]
    exact hα

end HodgeLean.Foundations.Motives
