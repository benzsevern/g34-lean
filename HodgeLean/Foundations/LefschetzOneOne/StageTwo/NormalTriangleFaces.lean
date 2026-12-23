module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RotatedLogarithmicSimplex
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass

@[expose] public section

noncomputable section
open Convexity AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual standard real normal face, expressed in the complex coordinate with real part first.
Source: HodgeConjecture standardFaceMap; Voisin I, Theorem 11.31. -/
def normalTriangleFace (i : Fin 3) : C(StdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0}) where
  toFun t := ⟨((standardFaceMap 1 i t).val 0 : ℂ) +
    ((standardFaceMap 1 i t).val 1 : ℂ) * Complex.I, by
      intro h
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        Complex.zero_re, Complex.add_im, Complex.mul_im, mul_one, Complex.zero_im,
        zero_add] at h0 h1
      apply (standardFaceMap 1 i t).property
      change (standardFaceMap 1 i t).val = 0
      ext j
      fin_cases j <;> assumption⟩
  continuous_toFun := by
    have hc := continuous_subtype_val.comp (standardFaceMap 1 i).continuous
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).comp hc)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hc)).mul continuous_const)

/-- The three standard normal faces have vertices `(i,-1-i)`, `(1,-1-i)` and `(1,i)` in their retained order.
Source: HodgeConjecture standardAffineSimplex and standardFaceMap. -/
theorem normalTriangleFace_formula (i : Fin 3) (t : StdSimplex ℝ (Fin 2)) :
    (normalTriangleFace i t).val =
      ![(t.weights 0 : ℂ) * Complex.I + (t.weights 1 : ℂ) * (-1 - Complex.I),
        (t.weights 0 : ℂ) + (t.weights 1 : ℂ) * (-1 - Complex.I),
        (t.weights 0 : ℂ) + (t.weights 1 : ℂ) * Complex.I] i := by
  change ((standardAffineSimplex 2 (StdSimplex.map i.succAbove t)) 0 : ℂ) +
    ((standardAffineSimplex 2 (StdSimplex.map i.succAbove t)) 1 : ℂ) * Complex.I = _
  simp only [standardAffineSimplex, StdSimplex.weights_map_apply,
    Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> norm_num [Fin.succAbove] <;> push_cast <;> ring

#print axioms normalTriangleFace_formula
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
