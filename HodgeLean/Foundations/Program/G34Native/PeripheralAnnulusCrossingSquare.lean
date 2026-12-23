module

public import HodgeLean.Foundations.Program.G34Native.PeripheralRadialInterpolation
public import HodgeLean.Foundations.Program.G34Native.PeripheralFixedStartSquare

@[expose] public section

/-! # An actual annular crossing square in the punctured plane -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The radial interpolation of a crossing path is an actual continuous square
in the complement of every mark strictly off its retained annular band. -/
def peripheralAnnulusCrossingSquare (S : Set ℂ) (inner outer : ℝ)
    (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (p : C(unitInterval, ℂ)) (hp : ∀ u, inner ≤ ‖p u‖ ∧ ‖p u‖ ≤ outer) :
    C(unitInterval × unitInterval, {z : ℂ // z ∉ S}) where
  toFun x := ⟨peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) x.1 (p x.2),
    peripheral_annulus_interpolation_avoids S hS x.1 (p x.2) (hp x.2)⟩
  continuous_toFun := ((peripheral_radial_interpolation_continuous _
    (peripheral_annulus_angle_continuous inner outer)).comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd))).subtype_mk _

/-- At the initial time the crossing square retains the original path literally. -/
theorem peripheral_annulus_crossing_square_zero (S : Set ℂ) (inner outer : ℝ)
    (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (p : C(unitInterval, ℂ)) (hp : ∀ u, inner ≤ ‖p u‖ ∧ ‖p u‖ ≤ outer) (u : unitInterval) :
    (peripheralAnnulusCrossingSquare S inner outer hS p hp (0, u) : ℂ) = p u :=
  peripheral_radial_interpolation_zero _ _

/-- At the final time the crossing square retains the actual annular twist. -/
theorem peripheral_annulus_crossing_square_one (S : Set ℂ) (inner outer : ℝ)
    (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (p : C(unitInterval, ℂ)) (hp : ∀ u, inner ≤ ‖p u‖ ∧ ‖p u‖ ≤ outer) (u : unitInterval) :
    (peripheralAnnulusCrossingSquare S inner outer hS p hp (1, u) : ℂ) =
      peripheralRadialMap (peripheralAnnulusAngle inner outer) (p u) :=
  peripheral_radial_interpolation_one _ _

/-- The outer endpoint is fixed throughout the actual crossing square. -/
theorem peripheral_annulus_crossing_square_outer (S : Set ℂ) {inner outer : ℝ}
    (hio : inner < outer) (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (p : C(unitInterval, ℂ)) (hp : ∀ u, inner ≤ ‖p u‖ ∧ ‖p u‖ ≤ outer)
    (houter : outer ≤ ‖p 0‖) (t : unitInterval) :
    (peripheralAnnulusCrossingSquare S inner outer hS p hp (t, 0) : ℂ) = p 0 :=
  peripheral_annulus_interpolation_outer hio t (p 0) houter

/-- The inner endpoint traverses one positive full circle throughout the square. -/
theorem peripheral_annulus_crossing_square_inner (S : Set ℂ) {inner outer : ℝ}
    (hio : inner < outer) (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    (p : C(unitInterval, ℂ)) (hp : ∀ u, inner ≤ ‖p u‖ ∧ ‖p u‖ ≤ outer)
    (hinner : ‖p 1‖ ≤ inner) (t : unitInterval) :
    (peripheralAnnulusCrossingSquare S inner outer hS p hp (t, 1) : ℂ) =
      Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * p 1 :=
  peripheral_annulus_interpolation_inner hio t (p 1) hinner

end HodgeLean.Foundations.Program.G34Native
