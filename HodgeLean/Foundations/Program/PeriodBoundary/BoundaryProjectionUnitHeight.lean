module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousProjectionEnvelope

@[expose] public section


/-! # Reference projection comparison on unit vertical intervals -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The actual projection estimate is uniform over a downward vertical
step of length at most one, with decay measured at its lower height.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_projection_unit_height {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (p : ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < K ∧
      ∀ m : ℝ, 1 ≤ m → 8 ≤ c * m → ∀ z : Fin n → ℍ,
      (∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im ∧ (z j).im ≤ m + 1) →
      ∀ i : Fin n, m ≤ (z i).im → ∀ v : ℍ,
      v.re = (z i).re → v.im = m →
      ‖d1b_proj (boundary_untwisted V z₀ (Function.update z i v) p) -
        d1b_proj (boundary_untwisted V z₀ z p)‖ ≤
      K * (m + 1) ^ D * Real.exp (-(Real.log 2 / 16) * (c * m)) := by
  obtain ⟨D, c, K, hc, hhalf, hK, hb⟩ :=
    boundary_simultaneous_projection_height_envelope hn V z₀ hT p a ha
  refine ⟨D, c, K, hc, hhalf, hK, ?_⟩
  intro m hm hcm z hz i hmi v hre him
  have hdiff : ‖(v : ℂ) - (z i : ℂ)‖ ≤ 1 := by
    calc
      _ ≤ |((v : ℂ) - (z i : ℂ)).re| + |((v : ℂ) - (z i : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 := by
        change |v.re - (z i).re| + |v.im - (z i).im| ≤ 1
        rw [hre, him, sub_self, abs_zero, zero_add]
        rw [abs_of_nonpos (by linarith)]
        linarith [(hz i).2.2]
  have himdiff : |((v : ℂ) - (z i : ℂ)).im| < c * (z i).im / 4 := by
    have hle := (Complex.abs_im_le_norm ((v : ℂ) - (z i : ℂ))).trans hdiff
    have hcmi : c * m ≤ c * (z i).im := mul_le_mul_of_nonneg_left hmi hc.le
    linarith
  have h := hb (m + 1) (by linarith) z hz i (hm.trans hmi)
    (hcm.trans (mul_le_mul_of_nonneg_left hmi hc.le)) v himdiff
  have hexp : Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) ≤
      Real.exp (-(Real.log 2 / 16) * (c * m)) := by
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log 2 / 16 := by positivity
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hmi hc.le) (neg_nonpos.mpr hlog)
  calc
    _ ≤ K * (m + 1) ^ D * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) *
        ‖(v : ℂ) - (z i : ℂ)‖ := h
    _ ≤ K * (m + 1) ^ D * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * 1 :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)

#print axioms boundary_simultaneous_projection_unit_height
end HodgeLean.Foundations.Program
