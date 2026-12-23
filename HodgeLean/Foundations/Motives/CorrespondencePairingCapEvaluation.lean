module

public import HodgeLean.Foundations.Motives.CorrespondenceTraceEvaluationCycle
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCapProduct

@[expose] public section

/-! # The retained cup-trace pairing as actual singular cap evaluation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonzero top homology class realizes the retained complementary pairing
by the constructed singular cap product. -/
theorem exists_pairing_cap_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∃ w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n), w ≠ 0 ∧
      ∀ (a : HQ X (2 * p)) (b : HQ X (2 * q)),
        pairing X n p q hd a b =
          cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * q)
            (cupComparison X (2 * q) b)
            (singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) (2 * p) (2 * q)
              (cupComparison X (2 * p) a)
              ((eqToIso (congrArg
                (fun m => Homology ℚ (TopCat.of (ComplexPoint X)) m)
                (show 2 * p + 2 * q = 2 * n by omega).symm)).hom w)) := by
  obtain ⟨w, hw, heval⟩ := exists_trace_evaluation_cycle X n hX
  refine ⟨w, hw, ?_⟩
  intro a b
  unfold pairing
  rw [← heval, cupComparison_cup]
  exact singular_cup_cap_evaluation_indexed _ _ _ _ _ _ _ _

#print axioms exists_pairing_cap_evaluation
end HodgeLean.Foundations.Motives
