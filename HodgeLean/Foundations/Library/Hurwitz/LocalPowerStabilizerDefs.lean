module
-- shake: keep-all

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle

public section

noncomputable section

open Set

namespace HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer

/-- The punctured disc of radius `r` about the origin.
Source: the centred disc in the local power model of a branched covering. -/
abbrev PuncturedDisc (r : ℝ) := {z : ℂ // z ≠ 0 ∧ ‖z‖ < r}

example : PuncturedDisc 1 := ⟨1 / 2, by norm_num, by norm_num [norm_div, Complex.norm_two]⟩

/-- Radial projection to the unit circle.
Source: polar coordinates on the punctured complex plane. -/
private def direction {r : ℝ} (z : PuncturedDisc r) : Circle :=
  ⟨z.val / (‖z.val‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr z.property.1)]⟩

/-- The direction expressed in turns.
Source: Mathlib `AddCircle.homeomorphCircle`. -/
private def angle (r : ℝ) : C(PuncturedDisc r, UnitAddCircle) :=
  let D : C(PuncturedDisc r, Circle) :=
    ⟨direction, (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      (fun z : PuncturedDisc r ↦ Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr z.property.1))).subtype_mk _⟩
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  ⟨fun z ↦ e.symm (D z), e.symm.continuous.comp D.continuous⟩

/-- Winding in counterclockwise turns, obtained by the radial direction map.
Source: Mathlib `AddCircle.windingNumber` and `AddCircle.homeomorphCircle`. -/
def winding {r : ℝ} {z : PuncturedDisc r} (l : Path.Homotopic.Quotient z z) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath (l.map (angle r)))

example (z : PuncturedDisc 1) : winding (Path.Homotopic.Quotient.refl z) = 0 := by
  change AddCircle.windingNumber (1 : FundamentalGroup UnitAddCircle (angle 1 z)) = 0
  exact congrArg Multiplicative.toAdd (map_one (AddCircle.windingNumberIso (angle 1 z)))

/-- The normalized local power model over a smaller concentric disc.
Source: the disc power map in the local normal form of a branched covering. -/
def scaledPower {r : ℝ} (a : ℝ) (ha : 0 < a) (har : a ≤ r) (n : ℕ) (hn : 0 < n) :
    C(PuncturedDisc 1, PuncturedDisc r) :=
  ⟨fun z ↦ ⟨(a : ℂ) * z.val ^ n, mul_ne_zero (by exact_mod_cast ha.ne')
    (pow_ne_zero n z.property.1), by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_pow]
      exact (mul_lt_of_lt_one_right ha
        (pow_lt_one₀ (norm_nonneg _) z.property.2 hn.ne')).trans_le har⟩,
    (continuous_const.mul (continuous_subtype_val.pow n)).subtype_mk _⟩

example :
    let z : PuncturedDisc 1 := ⟨1 / 2, by norm_num, by norm_num [norm_div, Complex.norm_two]⟩
    (scaledPower (1 / 2) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) 2
      (by decide) z).val = (1 / 8 : ℂ) := by
  change ((1 / 2 : ℝ) : ℂ) * (1 / 2 : ℂ) ^ 2 = (1 / 8 : ℂ)
  norm_num [Complex.ofReal_div]

end HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer
