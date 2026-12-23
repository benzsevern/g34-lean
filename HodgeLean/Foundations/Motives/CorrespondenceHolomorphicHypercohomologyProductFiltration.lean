module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicHypercohomologyProductCutoff
public import HodgeLean.Foundations.Motives.CorrespondenceHodgeFiltrationActualCutoffImage
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinearEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorClassFiltration

@[expose] public section

/-! # Multiplicativity of the literal Hodge filtration for holomorphic multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual holomorphic hypercohomology multiplication adds the bounds of the literal Hodge filtration. -/
theorem holomorphicHypercohomologyProduct_mem_hodgeFiltration
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q n m : ℕ)
    (a : ℍ^(n : ℤ)(X; Ω•(X))) (b : ℍ^(m : ℤ)(X; Ω•(X)))
    (ha : a ∈ hodgeFiltrationComplexSubmodule X (p : ℤ) (n : ℤ))
    (hb : b ∈ hodgeFiltrationComplexSubmodule X (q : ℤ) (m : ℤ)) :
    holomorphicHypercohomologyProduct X n m a b ∈
      hodgeFiltrationComplexSubmodule X ((p + q : ℕ) : ℤ) ((n + m : ℕ) : ℤ) := by
  obtain ⟨α, rfl⟩ := (mem_hodgeFiltrationComplexSubmodule_iff_actual_cutoff_image X p (n : ℤ) a).mp ha
  obtain ⟨β, rfl⟩ := (mem_hodgeFiltrationComplexSubmodule_iff_actual_cutoff_image X q (m : ℤ) b).mp hb
  rw [holomorphicHypercohomologyProduct_cutoff_images, filteredHolomorphicDeRhamTensorBilinear_apply]
  exact filteredHolomorphicDeRhamTensorClass_mul_mem_hodgeFiltration X p q n m α β

end HodgeLean.Foundations.Motives
