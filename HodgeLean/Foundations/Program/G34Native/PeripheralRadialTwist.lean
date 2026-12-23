module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Explicit radial twists of the plane -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Rotate each circle by the angle prescribed by its radius.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular twists. -/
def peripheralRadialMap (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ ‖z‖ : ℂ) * Complex.I) * z

/-- A radial twist preserves every radius exactly. -/
theorem peripheral_radial_norm (θ : ℝ → ℝ) (z : ℂ) :
    ‖peripheralRadialMap θ z‖ = ‖z‖ := by
  rw [peripheralRadialMap, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Reversing the angle function gives the inverse radial map. -/
theorem peripheral_radial_inverse (θ : ℝ → ℝ) (z : ℂ) :
    peripheralRadialMap (fun t => -θ t) (peripheralRadialMap θ z) = z := by
  change Complex.exp ((((-θ ‖peripheralRadialMap θ z‖) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp ((θ ‖z‖ : ℂ) * Complex.I) * z) = z
  rw [peripheral_radial_norm, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- A continuous radial angle gives a continuous plane map. -/
theorem peripheral_radial_continuous (θ : ℝ → ℝ) (hθ : Continuous θ) :
    Continuous (peripheralRadialMap θ) :=
  (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (hθ.comp continuous_norm)).mul continuous_const)).mul
    continuous_id

/-- The explicit radial twist is a plane homeomorphism.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1. -/
def peripheralRadialHomeomorph (θ : ℝ → ℝ) (hθ : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := peripheralRadialMap θ
  invFun := peripheralRadialMap (fun t => -θ t)
  left_inv := peripheral_radial_inverse θ
  right_inv z := by
    simpa only [neg_neg] using peripheral_radial_inverse (fun t => -θ t) z
  continuous_toFun := peripheral_radial_continuous θ hθ
  continuous_invFun := peripheral_radial_continuous (fun t => -θ t) hθ.neg

end HodgeLean.Foundations.Program.G34Native
