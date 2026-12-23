module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveCapBijective
public import HodgeLean.Foundations.Motives.CorrespondenceTraceEvaluationCycle

@[expose] public section

/-! # Actual rational trace duality in arbitrary complementary degrees
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original normalized trace gives a rational duality equivalence in all
complementary degrees, with the original cup order.
Source: Hatcher, Algebraic Topology, Theorem 3.30 and §3.3. -/
theorem exists_graded_trace_duality (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j : ℕ) (hX : TopologicalSpace.dim X.left = n) (hij : i + j = 2 * n) :
    ∃ E : HQ X i ≃ₗ[ℚ] Module.Dual ℚ (HQ X j),
      ∀ (a : HQ X i) (b : HQ X j),
        E a b = trace X n ((cupProductOf X).cup hij a b) := by
  obtain ⟨w₀, hw₀, htrace⟩ := exists_trace_evaluation_cycle X n hX
  let Y := TopCat.of (ComplexPoint X)
  let w : Homology ℚ Y (i + j) :=
    (eqToIso (congrArg (fun m => Homology ℚ Y m) hij.symm)).hom w₀
  have transport_nonzero : ∀ (k l : ℕ) (h : k = l) (v : Homology ℚ Y k), v ≠ 0 →
      (eqToIso (congrArg (fun m => Homology ℚ Y m) h)).hom v ≠ 0 := by
    intro k l h v hv
    subst l
    exact hv
  have hw : w ≠ 0 := transport_nonzero _ _ hij.symm w₀ hw₀
  let f : HQ X i →ₗ[ℚ] Homology ℚ Y j :=
    ((singularCohomologyCap ℚ Y i j).flip w).comp (cupComparison X i).toLinearMap
  have hf : Function.Bijective f :=
    (projective_singular_cap_bijective X n i j hX hij w hw).comp
      (cupComparison X i).bijective
  letI : FiniteDimensional ℚ (Homology ℚ Y j) :=
    finbetti_finiteHomology_of_compact (Fin (TopologicalSpace.dim X.left) → ℂ) j
  let B := (cupComparison X j).trans (cohomologyEquivDualHomology ℚ Y j)
  let D : Homology ℚ Y j ≃ₗ[ℚ] Module.Dual ℚ (HQ X j) :=
    (Module.evalEquiv ℚ (Homology ℚ Y j)).trans B.dualMap
  refine ⟨(LinearEquiv.ofBijective f hf).trans D, ?_⟩
  intro a b
  change cohomologyEquivDualHomology ℚ Y j (cupComparison X j b)
    (singularCohomologyCap ℚ Y i j (cupComparison X i a) w) = _
  rw [← htrace, cupComparison_cup]
  exact (singular_cup_cap_evaluation_indexed Y i j (2 * n) hij
    (cupComparison X i a) (cupComparison X j b) w₀).symm

#print axioms exists_graded_trace_duality
end HodgeLean.Foundations.Motives
