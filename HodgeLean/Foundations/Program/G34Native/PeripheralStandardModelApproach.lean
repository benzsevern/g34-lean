module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelSegments
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapCircle

@[expose] public section

/-! # The explicit common approach to a block circle -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A horizontal segment at the exterior height followed by descent to the top
of the circle. Both portions stay in the upper half-plane. -/
def peripheralStandardModelApproach (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 < r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardExteriorBase n)
      (peripheralStandardGapTop n a b r hr.le hin hout) := by
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := peripheralStandardIntervalCenter n a b +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := peripheralStandardIntervalCenter n a b + r * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y, peripheralStandardIntervalCenter]; positivity
  have hz : 0 < z.im := by simpa [z, peripheralStandardIntervalCenter] using hr
  exact (peripheralStandardModelSegment n x y
    (peripheral_standard_model_segment_upper n x y hx hy)).trans
      (peripheralStandardModelSegment n y z
        (peripheral_standard_model_segment_upper n y z hy hz))

/-- The explicit based block circle at the exterior base. -/
def peripheralStandardModelBoundary (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 < r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardExteriorBase n) :=
  (peripheralStandardModelApproach n a b r hr hin hout).trans
    ((peripheralStandardGapCircle n a b r hr.le hin hout).trans
      (peripheralStandardModelApproach n a b r hr hin hout).symm)

end HodgeLean.Foundations.Program.G34Native
