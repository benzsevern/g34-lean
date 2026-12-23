module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.CircleMapWinding

/-- Dividing a nonzero complex number by its norm gives a unit-circle point. -/
theorem radial_mem (z : {z : ℂ // z ≠ 0}) :
    (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr z.property)

/-- Radial projection of the punctured plane onto the unit circle.
Source: Hatcher, Algebraic Topology (2002), §1.1, proof of Theorem 1.8. -/
def radial : C({z : ℂ // z ≠ 0}, Circle) :=
  ⟨fun z ↦ ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), CircleMapWinding.radial_mem z⟩,
    (continuous_subtype_val.div (Complex.continuous_ofReal.comp
      continuous_subtype_val.norm) (fun z ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))).subtype_mk CircleMapWinding.radial_mem⟩

/-- The period-one parametrization, with positive orientation.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7. -/
def periodOne : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

@[simp] theorem periodOne_zero : periodOne 0 = 1 := by
  rw [periodOne, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

/-- The based loop obtained by normalizing radii and translating the image of 1 to 1.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorems 1.7 and 1.8. -/
def normalizedLoop (f : C(Circle, {z : ℂ // z ≠ 0})) :
    Path (0 : UnitAddCircle) 0 :=
  let p := AddCircle.zsmulLoop (1 : ℝ) 0 1
  ⟨⟨fun t ↦ periodOne.symm (radial (f (periodOne (p t))) * (radial (f 1))⁻¹),
    periodOne.symm.continuous.comp
      ((radial.continuous.comp (f.continuous.comp
        (periodOne.continuous.comp p.continuous))).mul continuous_const)⟩,
    by
      change periodOne.symm (radial (f (periodOne (p 0))) * (radial (f 1))⁻¹) = 0
      rw [p.source, AddCircle.coe_zero, periodOne_zero, mul_inv_cancel,
        ← periodOne_zero, periodOne.symm_apply_apply],
    by
      change periodOne.symm (radial (f (periodOne (p 1))) * (radial (f 1))⁻¹) = 0
      rw [p.target, AddCircle.coe_zero, periodOne_zero, mul_inv_cancel,
        ← periodOne_zero, periodOne.symm_apply_apply]⟩

/-- Integer winding of the positively parametrized, normalized loop.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7. -/
def wind (f : C(Circle, {z : ℂ // z ≠ 0})) : ℤ :=
  AddCircle.windingNumber (.of (.mk (normalizedLoop f)))

/-- A power map into the punctured plane.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7. -/
def powerMap (n : ℤ) : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨(z ^ n : Circle), Circle.coe_ne_zero _⟩,
    (continuous_subtype_val.comp
      (show Continuous (fun z : Circle ↦ z ^ n) from continuous_zpow n)).subtype_mk _⟩

/-- Pointwise product of punctured-plane maps.
Source: Hatcher, Algebraic Topology (2002), §1.1, proof of Theorem 1.7 via the exponential. -/
def mulMap (f g : C(Circle, {z : ℂ // z ≠ 0})) : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨(f z : ℂ) * (g z : ℂ), mul_ne_zero (f z).property (g z).property⟩,
    ((continuous_subtype_val.comp f.continuous).mul
      (continuous_subtype_val.comp g.continuous)).subtype_mk _⟩

/-- Pointwise inverse of a punctured-plane map.
Source: Hatcher, Algebraic Topology (2002), §1.1, proof of Theorem 1.7 via the exponential. -/
def invMap (f : C(Circle, {z : ℂ // z ≠ 0})) : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨(f z : ℂ)⁻¹, inv_ne_zero (f z).property⟩,
    ((continuous_subtype_val.comp f.continuous).inv₀
      (fun z ↦ (f z).property)).subtype_mk _⟩

example (f : C(Circle, {z : ℂ // z ≠ 0})) :
    wind f = AddCircle.windingNumber (.of (.mk (normalizedLoop f))) := rfl

end HodgeLean.Foundations.CircleMapWinding
