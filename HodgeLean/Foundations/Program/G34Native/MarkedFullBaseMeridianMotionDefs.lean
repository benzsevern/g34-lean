module
-- shake: keep-all

public import Mathlib.Data.Finset.Lattice.Fold
public import HodgeLean.Foundations.Program.G34Native.PeripheralRadialInterpolation

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

/-- Use the greatest moving radius and the least stationary radius as the annulus boundaries.
Source: G34 v1.5, Lemma 8.2; Mathlib finite lattice folds. -/
def supportRadii {ι : Type*} (c : ℂ) (x : ι → ℂ) (moving stationary : Finset ι)
    (hm : moving.Nonempty) (hs : stationary.Nonempty) : ℝ × ℝ :=
  (moving.sup' hm (fun i ↦ ‖x i - c‖), stationary.inf' hs (fun i ↦ ‖x i - c‖))

example : supportRadii 0 (fun i : Bool ↦ if i then 1 else 3)
    {true} {false} (by simp) (by simp) = (1, 3) := by
  simp [supportRadii]

/-- Translate the annular interpolation to the collapsed centre and scale its angle by the
powered meridian's turn count.
Source: G34 v1.5, Lemma 8.2; Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
def supportedMotion (c : ℂ) (radii : ℝ × ℝ) (n : ℕ) (t : unitInterval) :
    OnePoint ℂ ≃ₜ OnePoint ℂ :=
  let θ := peripheralAnnulusAngle radii.1 radii.2
  let e := (Homeomorph.addRight (-c)).onePointCongr
  e.trans ((peripheralRadialSphere (fun r ↦ ((t : ℝ) * n) * θ r)
    (continuous_const.mul (peripheral_annulus_angle_continuous _ _))).trans e.symm)

example (c : ℂ) (radii : ℝ × ℝ) (n : ℕ) (t : unitInterval) :
    supportedMotion c radii n t OnePoint.infty = OnePoint.infty := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
