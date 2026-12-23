module

public import HodgeLean.Foundations.Program.G34Native.PeripheralRadialTwist

@[expose] public section

/-! # Radial twists on the one-point compactification -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Extend the radial plane homeomorphism over the point at infinity.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
def peripheralRadialSphere (θ : ℝ → ℝ) (hθ : Continuous θ) :
    OnePoint ℂ ≃ₜ OnePoint ℂ := (peripheralRadialHomeomorph θ hθ).onePointCongr

/-- The extension fixes infinity literally. -/
theorem peripheral_radial_sphere_infty (θ : ℝ → ℝ) (hθ : Continuous θ) :
    peripheralRadialSphere θ hθ OnePoint.infty = OnePoint.infty := rfl

end HodgeLean.Foundations.Program.G34Native
