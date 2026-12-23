module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySkewExponentialChartBound
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizedMatrixEstimate
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizedPeriodChart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryConjugateLog
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLogPolarization

@[expose] public section

/-! # Uniform bounded charts for actual normalized exponential perturbations -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

set_option maxHeartbeats 400000 in
/-- Normalize the actual lifted flag to its retained reference flag. Nearby
period flags then remain in a fixed bounded chart after exponentiating a
normalized coordinate logarithm, for parameters bounded by a fixed positive
multiple of its height.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16). -/
theorem boundary_actual_perturbed_period_chart {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ w : Fin n → ℍ,
          d1b_dist V.weight (V.Q (boundary_cover n z₀))
            (d1_hodgeNumbers V (boundary_cover n z₀))
            (boundary_lifted V z₀ z) (boundary_lifted V z₀ w) < ENNReal.ofReal ε →
          ∀ (i : Fin n), 1 ≤ (z i).im → ∀ u : ℂ, ‖u‖ < c * (z i).im →
          ∃ Y : d1b_nilCoord (V.Q (boundary_cover n z₀)) (d1b_conj (boundary_lifted V z₀ z₀)),
            ‖Y‖ < r ∧ d1b_cell (boundary_lifted V z₀ z₀) (Y : _) =
              fun p ↦ (d1b_act g (boundary_lifted V z₀ w) p).map
                (e1_expNil (u • (g.toLinearMap *
                  (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ *
                  g.symm.toLinearMap))) := by
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  have hC := d1b_conj_mem V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀
  obtain ⟨δ, hδ, hb⟩ := boundary_skew_exp_cell_bound V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀.1.nondegenerate h₀.1.symm
    (d1b_periodDomain_subset_compactDual _ _ _ h₀) hC.1 hC.2 r hr
  obtain ⟨K, hK, hk⟩ := boundary_normalized_coordinate_log_matrix_bound hn V z₀ hT
  obtain ⟨ε, hε, hg⟩ := boundary_actual_normalized_period_chart V z₀ δ hδ
  refine ⟨ε, δ / K, hε, div_pos hδ hK, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hchart⟩ := hg z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro w hw i hy u hu
  obtain ⟨Y, hY, heq⟩ := hchart w hw
  let N := (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ
  let A := g.toLinearMap * N * g.symm.toLinearMap
  have hN : IsNilpotent N :=
    (e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ i).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)
  obtain ⟨hAnil, hAskew⟩ := boundary_conjugate_nilpotent_skew
    ((V.Q (boundary_cover n z₀)).baseChange ℂ) g hgQ.isometry N hN
    (e1bor_skew_baseChange (boundary_coordinate_log_skew V z₀ i))
  have huskew : ∀ x y, (V.Q (boundary_cover n z₀)).baseChange ℂ ((u • A) x) y +
      (V.Q (boundary_cover n z₀)).baseChange ℂ x ((u • A) y) = 0 := by
    intro x y
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [← mul_add, hAskew, mul_zero]
  have hsmall : ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) (u • A)‖ < δ := by
    rw [map_smul, norm_smul]
    apply (mul_le_mul_of_nonneg_left (hk z g hgQ hgz i hy) (norm_nonneg u)).trans_lt
    have hu' : ‖u‖ < δ * (z i).im / K := by
      simpa only [div_mul_eq_mul_div] using hu
    rw [← mul_div_assoc, div_lt_iff₀ (z i).im_pos]
    exact (lt_div_iff₀ hK).mp hu'
  obtain ⟨Z, hZ, hZe⟩ := hb (u • A) Y (hAnil.smul u) huskew hsmall hY
  refine ⟨Z, hZ, ?_⟩
  convert! hZe using 1
  rw [heq]

#print axioms boundary_actual_perturbed_period_chart
end HodgeLean.Foundations.Program
