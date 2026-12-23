module

public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyPullbackNaturality

@[expose] public section

/-! # Functoriality of the actual Hodge filtration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Holomorphic de Rham pullback preserves the existing Hodge filtration. -/
theorem deRhamInverseImagePullback_mem_hodgeFiltration {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p n : ℤ) (α : H_dR^n(Y)) (hα : α ∈ F^p H_dR^n(Y)) :
    hypercohomologyInverseImagePullback f (deRhamInverseImagePullback f) n α ∈
      F^p H_dR^n(X) := by
  obtain ⟨β, rfl⟩ := hα
  refine ⟨hypercohomologyInverseImagePullback f
    (filteredDeRhamInverseImagePullback f p) n β, ?_⟩
  exact (hypercohomologyInverseImagePullback_naturality f
    (hodgeFilteredDeRhamInclusion Y p) (hodgeFilteredDeRhamInclusion X p)
    (filteredDeRhamInverseImagePullback f p) (deRhamInverseImagePullback f)
    (filteredDeRhamInverseImagePullback_inclusion f p) n β).symm

end HodgeLean.Foundations.Motives
