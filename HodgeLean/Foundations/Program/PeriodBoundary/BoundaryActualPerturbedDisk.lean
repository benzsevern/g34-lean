module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualPerturbedChart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryRelativeHyperbolicBall

@[expose] public section

/-! # Actual normalized perturbed period charts on growing coordinate disks -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

set_option maxHeartbeats 400000 in
/-- One fixed bounded reference chart contains each normalized actual
coordinate perturbation on disks of radius proportional to its height.
The normalization depends only on the centre, not on the varying coordinate
or perturbation parameter.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16). -/
theorem boundary_actual_perturbed_coordinate_disk {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → ∀ v : ℍ,
          dist (z i : ℂ) (v : ℂ) < c * (z i).im →
          ∀ u : ℂ, ‖u‖ < c * (z i).im →
          ∃ Y : d1b_nilCoord (V.Q (boundary_cover n z₀)) (d1b_conj (boundary_lifted V z₀ z₀)),
            ‖Y‖ < r ∧ d1b_cell (boundary_lifted V z₀ z₀) (Y : _) =
              fun p ↦ (d1b_act g (boundary_lifted V z₀ (Function.update z i v)) p).map
                (e1_expNil (u • (g.toLinearMap *
                  (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ *
                  g.symm.toLinearMap))) := by
  classical
  obtain ⟨ε, c₀, hε, hc₀, hchart⟩ := boundary_actual_perturbed_period_chart hn V z₀ hT r hr
  obtain ⟨A, hA, hd⟩ := boundary_lifted_product_distance hn V z₀
  obtain ⟨c₁, hc₁, hc₁half, hball⟩ := boundary_relative_hyperbolic_ball (ε / A) (div_pos hε hA)
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, (min_le_right _ _).trans hc₁half, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hb⟩ := hchart z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy v hv u hu
  have hv' : dist (z i : ℂ) (v : ℂ) < c₁ * (z i).im :=
    hv.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (z i).im_pos.le)
  have hsum : ∑ j, dist (z j) (Function.update z i v j) = dist (z i) v := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · simp
  have hdist : d1b_dist V.weight (V.Q (boundary_cover n z₀))
      (d1_hodgeNumbers V (boundary_cover n z₀))
      (boundary_lifted V z₀ z) (boundary_lifted V z₀ (Function.update z i v)) < ENNReal.ofReal ε := by
    apply (hd z (Function.update z i v)).trans_lt
    rw [hsum, ENNReal.ofReal_lt_ofReal_iff hε]
    exact (lt_div_iff₀' hA).mp (hball (z i) v hv')
  exact hb (Function.update z i v) hdist i hy u
    (hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (z i).im_pos.le))

#print axioms boundary_actual_perturbed_coordinate_disk
end HodgeLean.Foundations.Program
