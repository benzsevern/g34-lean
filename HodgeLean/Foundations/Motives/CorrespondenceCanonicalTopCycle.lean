module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedCapEvaluation

@[expose] public section

/-! # The top homology class fixed by the retained trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation on all actual top cohomology classes uniquely determines the trace-normalized top class. -/
theorem trace_evaluation_cycle_unique (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (w w' : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n))
    (hw : ∀ a : HQ X (2 * n),
      cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
        (cupComparison X (2 * n) a) w = trace X n a)
    (hw' : ∀ a : HQ X (2 * n),
      cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
        (cupComparison X (2 * n) a) w' = trace X n a) : w = w' := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨a, rfl⟩ := ((cupComparison X (2 * n)).trans
    (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n))).surjective l
  change cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
    (cupComparison X (2 * n) a) (w - w') = 0
  rw [map_sub, hw, hw', sub_self]

/-- The actual top homology class selected by the retained trace normalization. -/
def canonicalTopCycle (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n) :=
  Classical.choose (exists_trace_evaluation_cycle X n hX)

/-- The selected top class is nonzero and evaluates to the original trace. -/
theorem canonicalTopCycle_spec (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    canonicalTopCycle X n hX ≠ 0 ∧
      ∀ a : HQ X (2 * n),
        cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
          (cupComparison X (2 * n) a) (canonicalTopCycle X n hX) = trace X n a := by
  exact Classical.choose_spec (exists_trace_evaluation_cycle X n hX)

/-- Cap with the canonical top class evaluates to the actual ordered complementary pairing. -/
theorem canonicalTopCycle_cap_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n)
    (a : HQ X (2 * p)) (b : HQ X (2 * q)) :
    cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * q)
      (cupComparison X (2 * q) b)
      (complementaryCap X n p q hd (canonicalTopCycle X n hX) a) =
      pairing X n p q hd a b := by
  obtain ⟨w, hw, ht, he⟩ := exists_normalized_complementary_cap X n p q hX hd
  have h := trace_evaluation_cycle_unique X n w (canonicalTopCycle X n hX)
    ht (canonicalTopCycle_spec X n hX).2
  rw [h] at he
  exact he a b

end HodgeLean.Foundations.Motives
