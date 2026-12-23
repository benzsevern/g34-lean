module

public import HodgeLean.Foundations.Motives.CorrespondenceTraceEvaluationCycle
public import HodgeLean.RealDefs.FiniteBettiCompact

@[expose] public section

/-! # The actual top singular homology line
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained actual top singular homology has rational dimension one. -/
theorem top_singular_homology_finrank (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    Module.finrank ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) = 1 := by
  letI : FiniteDimensional ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) :=
    finbetti_finiteHomology_of_compact (Fin (TopologicalSpace.dim X.left) → ℂ) (2 * n)
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  have he := ((cupComparison X (2 * n)).trans
    (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n))).finrank_eq
  rw [Subspace.dual_finrank_eq] at he
  rw [← he, I.finrank_eq, Module.finrank_self]

#print axioms top_singular_homology_finrank
end HodgeLean.Foundations.Motives
