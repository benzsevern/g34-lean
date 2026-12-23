module

public import HodgeLean.Foundations.Program.G34Native.PeripheralRadialTwist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A continuous full-turn angle supported on an annulus -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The angle is a full turn on the inner disk and zero outside the outer disk.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
def peripheralAnnulusAngle (inner outer t : ℝ) : ℝ :=
  (2 * Real.pi) * max 0 (min 1 ((outer - t) / (outer - inner)))

/-- The radial angle varies continuously across both annulus boundaries. -/
theorem peripheral_annulus_angle_continuous (inner outer : ℝ) :
    Continuous (peripheralAnnulusAngle inner outer) :=
  continuous_const.mul (continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const _)))

end HodgeLean.Foundations.Program.G34Native
