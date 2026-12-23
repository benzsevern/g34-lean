module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionChartClass

@[expose] public section

/-! # Positive local degree of the annular first-triangle coordinates -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Interpolate the identity with the annular triangle's real linear map.
Source: Hatcher, Algebraic Topology, §3.3, homotopy invariance of local degree. -/
def annularTriangleLinearDeformation (a b t : ℝ) (z : ℂ) : ℂ :=
  (((1 - t + t * a) * z.re + t * a * z.im : ℝ) : ℂ) +
    (((-t * b * z.re + (1 - t) * z.im : ℝ) : ℂ) * Complex.I)

/-- Positive normal width and positive vertical period keep the entire
linear deformation away from zero on the punctured plane.
Source: the positive determinant `(1-t)*(1-t+t*a) + t^2*a*b`. -/
theorem annularTriangleLinearDeformation_zero_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (t : unitInterval) (z : ℂ) :
    annularTriangleLinearDeformation a b t z = 0 ↔ z = 0 := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hd : 0 < (1 - (t : ℝ)) * (1 - (t : ℝ) + (t : ℝ) * a) +
      (t : ℝ) ^ 2 * a * b := by
    by_cases ht : (t : ℝ) = 1
    · rw [ht]
      nlinarith [mul_pos ha hb]
    · have ht : (t : ℝ) < 1 := lt_of_le_of_ne ht1 ht
      have hp : 0 < 1 - (t : ℝ) := sub_pos.mpr ht
      have hq : 0 < 1 - (t : ℝ) + (t : ℝ) * a :=
        add_pos_of_pos_of_nonneg hp (mul_nonneg ht0 ha.le)
      have hn : 0 ≤ (t : ℝ) ^ 2 * a * b :=
        mul_nonneg (mul_nonneg (sq_nonneg _) ha.le) hb.le
      exact add_pos_of_pos_of_nonneg (mul_pos hp hq) hn
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [annularTriangleLinearDeformation, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_add,
      add_zero, Complex.zero_re, Complex.zero_im] at hr hi
    have hx : ((1 - (t : ℝ)) * (1 - (t : ℝ) + (t : ℝ) * a) +
        (t : ℝ) ^ 2 * a * b) * z.re = 0 := by
      linear_combination (1 - (t : ℝ)) * hr - ((t : ℝ) * a) * hi
    have hy : ((1 - (t : ℝ)) * (1 - (t : ℝ) + (t : ℝ) * a) +
        (t : ℝ) ^ 2 * a * b) * z.im = 0 := by
      linear_combination ((t : ℝ) * b) * hr + (1 - (t : ℝ) + (t : ℝ) * a) * hi
    exact Complex.ext ((mul_eq_zero.mp hx).resolve_left hd.ne')
      ((mul_eq_zero.mp hy).resolve_left hd.ne')
  · rintro rfl
    simp [annularTriangleLinearDeformation]

/-- Joint continuity of the specified linear deformation. -/
theorem continuous_annularTriangleLinearDeformation (a b : ℝ) :
    Continuous (fun p : ℝ × ℂ ↦ annularTriangleLinearDeformation a b p.1 p.2) := by
  unfold annularTriangleLinearDeformation
  fun_prop

end HodgeLean.Foundations.Program.G34Native
