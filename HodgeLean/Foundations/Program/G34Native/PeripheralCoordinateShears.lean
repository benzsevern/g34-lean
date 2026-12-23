module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFinitePlateau
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Coordinate shears with translation germs -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Horizontal displacement depending continuously on the height. -/
def peripheralHorizontalShear (f : C(ℝ, ℝ)) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re + f z.im, z.im⟩
  invFun z := ⟨z.re - f z.im, z.im⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop

/-- Vertical displacement depending continuously on the real coordinate. -/
def peripheralVerticalShear (f : C(ℝ, ℝ)) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + f z.re⟩
  invFun z := ⟨z.re, z.im - f z.re⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop

/-- A horizontal shear is a translation near a point where its displacement is constant. -/
theorem peripheral_horizontal_translation_germ (f : C(ℝ, ℝ)) (a : ℂ) (c : ℝ)
    (hf : f =ᶠ[𝓝 a.im] (fun _ => c)) :
    peripheralHorizontalShear f =ᶠ[𝓝 a] (fun z => z + (c : ℂ)) := by
  have h := hf.comp_tendsto Complex.continuous_im.continuousAt
  filter_upwards [h] with z hz
  change f z.im = c at hz
  apply Complex.ext <;> simp [peripheralHorizontalShear, hz]

/-- A vertical shear is a translation near a point where its displacement is constant. -/
theorem peripheral_vertical_translation_germ (f : C(ℝ, ℝ)) (a : ℂ) (c : ℝ)
    (hf : f =ᶠ[𝓝 a.re] (fun _ => c)) :
    peripheralVerticalShear f =ᶠ[𝓝 a] (fun z => z + (c : ℂ) * Complex.I) := by
  have h := hf.comp_tendsto Complex.continuous_re.continuousAt
  filter_upwards [h] with z hz
  change f z.re = c at hz
  apply Complex.ext <;> simp [peripheralVerticalShear, hz]

#print axioms peripheralHorizontalShear
#print axioms peripheralVerticalShear
#print axioms peripheral_horizontal_translation_germ
#print axioms peripheral_vertical_translation_germ
end HodgeLean.Foundations.Program.G34Native
