module

public import HodgeLean.Foundations.Motives.CorrespondenceTopHomologyRank
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycle

@[expose] public section

/-! # Exact top-cycle normalization by one original point class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation one against an actual point class identifies every top
homology class with the original canonical top cycle.
Source: Hatcher, Algebraic Topology, Theorem 3.26 and §3.3. -/
theorem topCycle_eq_canonical_of_point_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (x : X.left) (hx : Order.coheight x = n)
    (y : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n))
    (hy : cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
      (cupComparison X (2 * n) (cycleComponentSheafClass X x hx)) y = 1) :
    y = canonicalTopCycle X n hX := by
  letI : FiniteDimensional ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) :=
    finbetti_finiteHomology_of_compact (Fin (TopologicalSpace.dim X.left) → ℂ) (2 * n)
  have hmultiple := (finrank_eq_one_iff_of_nonzero'
    (canonicalTopCycle X n hX) (canonicalTopCycle_spec X n hX).1).mp
      (top_singular_homology_finrank X n hX)
  obtain ⟨r, rfl⟩ := hmultiple y
  rw [map_smul, (canonicalTopCycle_spec X n hX).2,
    trace_point_normalization X n hX x hx, smul_eq_mul, mul_one] at hy
  rw [hy, one_smul]

end HodgeLean.Foundations.Motives
