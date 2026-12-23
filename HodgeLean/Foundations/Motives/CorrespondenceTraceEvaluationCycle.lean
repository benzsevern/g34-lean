module

public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # The retained normalized trace as evaluation on an actual top homology class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual normalized trace is evaluation on a nonzero singular top
homology class under the retained rational singular comparison. -/
theorem exists_trace_evaluation_cycle (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    ∃ w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n), w ≠ 0 ∧
      ∀ a : HQ X (2 * n),
        cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
          (cupComparison X (2 * n) a) w = trace X n a := by
  classical
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  have htrace : I.toLinearMap = trace X n := eq_trace_of_point_normalization X n hX I hI
  let v := I.symm 1
  have hIv : I v = 1 := I.apply_symm_apply _
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg I h
    rw [hIv, map_zero] at he
    exact one_ne_zero he
  let E := (cupComparison X (2 * n)).trans
    (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n))
  have hEv : E v ≠ 0 := by
    intro h
    exact hv (E.injective (h.trans E.map_zero.symm))
  have hex : ∃ w, E v w ≠ 0 := by
    by_contra hn
    apply hEv
    apply LinearMap.ext
    intro w
    exact not_ne_iff.mp (fun hw => hn ⟨w, hw⟩)
  obtain ⟨w, hw⟩ := hex
  let w' := (E v w)⁻¹ • w
  have hnorm : E v w' = 1 := by
    change E v ((E v w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hw' : w' ≠ 0 := by
    intro h
    have he := hnorm
    rw [h, map_zero] at he
    exact zero_ne_one he
  refine ⟨w', hw', ?_⟩
  intro a
  have hrep : a = I a • v := by
    apply I.injective
    rw [map_smul, hIv, smul_eq_mul, mul_one]
  change E a w' = trace X n a
  calc
    E a w' = E (I a • v) w' := congrArg (fun t => E t w') hrep
    _ = I a • (E v w') := congrArg
      (fun t : Module.Dual ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) => t w')
      (E.map_smul (I a) v)
    _ = I a := by rw [hnorm, smul_eq_mul, mul_one]
    _ = trace X n a := congrArg (fun t : HQ X (2 * n) →ₗ[ℚ] ℚ => t a) htrace

#print axioms exists_trace_evaluation_cycle
end HodgeLean.Foundations.Motives
