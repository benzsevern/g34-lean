module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousMarking
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizerOperatorGrowth

@[expose] public section


/-! # Polynomial bounds for the central simultaneous marking -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The forward and backward central reference maps have uniform polynomial
bounds in coefficient norms and height powers, above any positive floor.
When monodromy is unipotent these are the two inverse marking maps used in
the actual simultaneous projection estimate.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_marking_polynomial_growth {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (a : ℝ) (ha : 0 < a) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      (∀ i, |(z i).re| ≤ 1 ∧ a ≤ (z i).im) →
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
          (boundary_simultaneousForward V z₀ z g)‖ ≤
        K * (1 + ∑ i, ‖(z i : ℂ)‖) ^ Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀)) *
          ∏ i, (1 + (z i).im) ^ B ∧
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
          (boundary_simultaneousBackward V z₀ z g)‖ ≤
        K * (1 + ∑ i, ‖(z i : ℂ)‖) ^ Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀)) *
          ∏ i, (1 + (z i).im) ^ B := by
  let N := fun k ↦ (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ
  obtain ⟨C, hC, he⟩ := boundary_reference_expNil_sum_growth N
  obtain ⟨B, K, hB, hK, hgrowth⟩ := boundary_normalizing_operator_polynomial_growth hn V z₀ a ha
  refine ⟨B, C * K, hB, mul_pos hC hK, ?_⟩
  intro z g hz hg hgz
  have hE := he (fun k ↦ (z k : ℂ))
  have hG := hgrowth z g hz hg hgz
  unfold boundary_simultaneousForward boundary_simultaneousBackward
  change ‖PeriodDomainGeometryGeo_theta _ ((e1_expNil (∑ k, (z k : ℂ) • N k)) *
      g.symm.toLinearMap)‖ ≤ _ ∧
    ‖PeriodDomainGeometryGeo_theta _ (g.toLinearMap * (e1_expNil (-(∑ k, (z k : ℂ) • N k))))‖ ≤ _
  simp only [map_mul]
  constructor
  · exact (norm_mul_le _ _).trans ((mul_le_mul hE.1 hG.2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · exact (norm_mul_le _ _).trans ((mul_le_mul hG.1 hE.2 (norm_nonneg _) (by positivity)).trans_eq (by ring))

#print axioms boundary_simultaneous_marking_polynomial_growth

set_option maxHeartbeats 400000 in
/-- On a fundamental strip with bounded coordinate heights, the two
central maps have a single natural-power bound in the height envelope.
The bound is uniform in the normalizer and includes partial boundary strata.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_marking_height_bound {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      (∀ i, |(z i).re| ≤ 1 ∧ a ≤ (z i).im ∧ (z i).im ≤ R) →
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
          (boundary_simultaneousForward V z₀ z g)‖ ≤ C * R ^ D ∧
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
          (boundary_simultaneousBackward V z₀ z g)‖ ≤ C * R ^ D := by
  obtain ⟨B, K, hB, hK, hb⟩ := boundary_simultaneous_marking_polynomial_growth hn V z₀ a ha
  obtain ⟨q, hq⟩ := exists_nat_gt B
  let d := Module.finrank ℂ (V.L.cFiber (boundary_cover n z₀))
  let A : ℝ := 1 + 2 * n
  refine ⟨d + q * n, K * A ^ d * 2 ^ (q * n), by dsimp [A]; positivity, ?_⟩
  intro R hR z g hz hg hgz
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  have hnorm (i : Fin n) : ‖(z i : ℂ)‖ ≤ 2 * R := by
    have h := Complex.norm_le_abs_re_add_abs_im (z i : ℂ)
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      abs_of_pos (z i).im_pos] at h
    linarith [(hz i).1, (hz i).2.2]
  have hsum : ∑ i, ‖(z i : ℂ)‖ ≤ (n : ℝ) * (2 * R) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hnorm i)
  have hbase : 1 + ∑ i, ‖(z i : ℂ)‖ ≤ A * R := by
    dsimp [A]
    nlinarith
  have hpower (i : Fin n) : (1 + (z i).im) ^ B ≤ (2 * R) ^ q := by
    calc
      _ ≤ (1 + (z i).im) ^ (q : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(z i).im_pos]) hq.le
      _ = (1 + (z i).im) ^ q := Real.rpow_natCast _ _
      _ ≤ (2 * R) ^ q := pow_le_pow_left₀ (by positivity) (by linarith [(hz i).2.2]) q
  have hprod : ∏ i, (1 + (z i).im) ^ B ≤ (2 * R) ^ (q * n) := by
    have h : (∏ i, (1 + (z i).im) ^ B) ≤ ∏ _ : Fin n, (2 * R) ^ q :=
      Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hpower i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using h
  have hbound : K * (1 + ∑ i, ‖(z i : ℂ)‖) ^ d * (∏ i, (1 + (z i).im) ^ B) ≤
      (K * A ^ d * 2 ^ (q * n)) * R ^ (d + q * n) := by
    calc
      _ ≤ K * (A * R) ^ d * (2 * R) ^ (q * n) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) hK.le
        · exact hprod
        · positivity
        · positivity
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring
  have hh := hb z g (fun i ↦ ⟨(hz i).1, (hz i).2.1⟩) hg hgz
  exact ⟨hh.1.trans hbound, hh.2.trans hbound⟩

#print axioms boundary_simultaneous_marking_height_bound
end HodgeLean.Foundations.Program
