module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCoordinateShears
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # Composition and inversion of translation germs -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Composing two translation germs adds their displacements at the actual image point. -/
theorem peripheral_translation_germ_comp (e f : ℂ ≃ₜ ℂ) (a c d : ℂ)
    (he : e =ᶠ[𝓝 a] (fun z => z + c))
    (hf : f =ᶠ[𝓝 (e a)] (fun z => z + d)) :
    e.trans f =ᶠ[𝓝 a] (fun z => z + (c + d)) := by
  have hh := hf.comp_tendsto e.continuous.continuousAt
  filter_upwards [he, hh] with z hz hhz
  change f (e z) = e z + d at hhz
  change f (e z) = _
  rw [hhz, hz, add_assoc]

/-- The inverse of a translation germ has the opposite displacement. -/
theorem peripheral_translation_germ_inverse (e : ℂ ≃ₜ ℂ) (a c : ℂ)
    (he : e =ᶠ[𝓝 a] (fun z => z + c)) :
    e.symm =ᶠ[𝓝 (e a)] (fun z => z - c) := by
  have hh := he.comp_tendsto
    (show Filter.Tendsto e.symm (𝓝 (e a)) (𝓝 a) by
      simpa only [e.symm_apply_apply] using (e.symm.continuous.continuousAt (x := e a)).tendsto)
  filter_upwards [hh] with z hz
  change e (e.symm z) = e.symm z + c at hz
  rw [e.apply_symm_apply] at hz
  exact eq_sub_iff_add_eq.mpr hz.symm

#print axioms peripheral_translation_germ_comp
#print axioms peripheral_translation_germ_inverse
end HodgeLean.Foundations.Program.G34Native
