module

public import HodgeLean.Foundations.Motives.CorrespondencePairingCapCriterion

@[expose] public section

/-! # Normalized cap classes with their original trace evaluation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same nonzero top class realizes the original trace and the ordered
complementary pairing under the actual cap map.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem exists_normalized_complementary_cap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∃ w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n), w ≠ 0 ∧
      (∀ a : HQ X (2 * n),
        cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
          (cupComparison X (2 * n) a) w = trace X n a) ∧
      ∀ (a : HQ X (2 * p)) (b : HQ X (2 * q)),
        cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * q)
          (cupComparison X (2 * q) b) (complementaryCap X n p q hd w a) =
            pairing X n p q hd a b := by
  obtain ⟨w, hw, ht⟩ := exists_trace_evaluation_cycle X n hX
  refine ⟨w, hw, ht, ?_⟩
  intro a b
  unfold pairing
  rw [← ht, cupComparison_cup]
  exact (singular_cup_cap_evaluation_indexed _ _ _ _ _ _ _ _).symm

#print axioms exists_normalized_complementary_cap
end HodgeLean.Foundations.Motives
