module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusAngle
public import HodgeLean.Foundations.Program.G34Native.PeripheralRadialSphere

@[expose] public section

/-! # Fixed regions of the annular twist -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The angle is zero on and beyond the outer boundary. -/
theorem peripheral_annulus_angle_outer {inner outer t : ℝ}
    (hio : inner < outer) (ht : outer ≤ t) :
    peripheralAnnulusAngle inner outer t = 0 := by
  have hq : (outer - t) / (outer - inner) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)
  unfold peripheralAnnulusAngle
  rw [min_eq_right (by linarith), max_eq_left hq, mul_zero]

/-- The angle is a full turn on and within the inner boundary. -/
theorem peripheral_annulus_angle_inner {inner outer t : ℝ}
    (hio : inner < outer) (ht : t ≤ inner) :
    peripheralAnnulusAngle inner outer t = 2 * Real.pi := by
  have hq : 1 ≤ (outer - t) / (outer - inner) :=
    (le_div_iff₀ (by linarith : 0 < outer - inner)).mpr (by linarith)
  unfold peripheralAnnulusAngle
  rw [min_eq_left hq, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), mul_one]

/-- The annular homeomorphism fixes both complementary regions pointwise.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
theorem peripheral_annulus_plane_fixed {inner outer : ℝ} (hio : inner < outer)
    (z : ℂ) (hz : ‖z‖ ≤ inner ∨ outer ≤ ‖z‖) :
    peripheralRadialHomeomorph (peripheralAnnulusAngle inner outer)
      (peripheral_annulus_angle_continuous inner outer) z = z := by
  change peripheralRadialMap (peripheralAnnulusAngle inner outer) z = z
  unfold peripheralRadialMap
  rcases hz with hz | hz
  · rw [peripheral_annulus_angle_inner hio hz]
    simp
  · rw [peripheral_annulus_angle_outer hio hz]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- The compactified annular twist fixes infinity and every point off its annulus. -/
theorem peripheral_annulus_sphere_fixed {inner outer : ℝ} (hio : inner < outer)
    (z : OnePoint ℂ)
    (hz : ∀ w : ℂ, (w : OnePoint ℂ) = z → ‖w‖ ≤ inner ∨ outer ≤ ‖w‖) :
    peripheralRadialSphere (peripheralAnnulusAngle inner outer)
      (peripheral_annulus_angle_continuous inner outer) z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
      change (peripheralRadialMap (peripheralAnnulusAngle inner outer) w : OnePoint ℂ) = _
      exact congrArg (fun v : ℂ => (v : OnePoint ℂ)) (peripheral_annulus_plane_fixed hio w (hz w rfl))

end HodgeLean.Foundations.Program.G34Native
