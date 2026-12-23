module

public import Mathlib.Topology.UnitInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusSupport

@[expose] public section

/-! # A retained radial interpolation through a puncture-free annular band -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Rotate through the retained fraction of the prescribed radial angle. -/
def peripheralRadialInterpolation (θ : ℝ → ℝ) (t : unitInterval) (z : ℂ) : ℂ :=
  peripheralRadialMap (fun r => (t : ℝ) * θ r) z

/-- The interpolation retains each radius at every parameter value. -/
theorem peripheral_radial_interpolation_norm (θ : ℝ → ℝ) (t : unitInterval) (z : ℂ) :
    ‖peripheralRadialInterpolation θ t z‖ = ‖z‖ := peripheral_radial_norm _ _

/-- The radial interpolation is jointly continuous in time and the plane point. -/
theorem peripheral_radial_interpolation_continuous (θ : ℝ → ℝ) (hθ : Continuous θ) :
    Continuous (fun x : unitInterval × ℂ => peripheralRadialInterpolation θ x.1 x.2) := by
  unfold peripheralRadialInterpolation peripheralRadialMap
  dsimp only
  fun_prop

/-- At time zero the interpolation is the identity. -/
theorem peripheral_radial_interpolation_zero (θ : ℝ → ℝ) (z : ℂ) :
    peripheralRadialInterpolation θ 0 z = z := by
  simp [peripheralRadialInterpolation, peripheralRadialMap]

/-- At time one the interpolation is the specified radial map. -/
theorem peripheral_radial_interpolation_one (θ : ℝ → ℝ) (z : ℂ) :
    peripheralRadialInterpolation θ 1 z = peripheralRadialMap θ z := by
  simp [peripheralRadialInterpolation]

/-- The outer edge remains fixed at every interpolation time. -/
theorem peripheral_annulus_interpolation_outer {inner outer : ℝ} (hio : inner < outer)
    (t : unitInterval) (z : ℂ) (hz : outer ≤ ‖z‖) :
    peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) t z = z := by
  unfold peripheralRadialInterpolation peripheralRadialMap
  dsimp only
  rw [peripheral_annulus_angle_outer hio hz]
  simp

/-- The inner edge describes one literal positive full circle over interpolation time. -/
theorem peripheral_annulus_interpolation_inner {inner outer : ℝ} (hio : inner < outer)
    (t : unitInterval) (z : ℂ) (hz : ‖z‖ ≤ inner) :
    peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) t z =
      Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * z := by
  unfold peripheralRadialInterpolation peripheralRadialMap
  dsimp only
  rw [peripheral_annulus_angle_inner hio hz]

/-- Rotating a point in the retained band avoids every mark strictly off that band. -/
theorem peripheral_annulus_interpolation_avoids (S : Set ℂ) {inner outer : ℝ}
    (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (t : unitInterval) (z : ℂ) (hz : inner ≤ ‖z‖ ∧ ‖z‖ ≤ outer) :
    peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) t z ∉ S := by
  intro hmem
  have h := hS _ hmem
  rw [peripheral_radial_interpolation_norm] at h
  rcases h with h | h <;> linarith

end HodgeLean.Foundations.Program.G34Native
