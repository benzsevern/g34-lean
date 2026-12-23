module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalTriangleFaces

@[expose] public section

noncomputable section
open Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Negating the first normal face and retaining the other two gives branch-cut-free logarithms in their original face order.
Source: HodgeConjecture standardFaceMap; Mathlib Complex.slitPlane. -/
theorem normalTriangleFace_slitPlane (i : Fin 3) (t : StdSimplex ℝ (Fin 2)) :
    (![-1, 1, 1] i : ℂ) * (normalTriangleFace i t).val ∈ Complex.slitPlane := by
  have h0 := t.weights_nonneg 0
  have h1 := t.weights_nonneg 1
  have hsum : t.weights 0 + t.weights 1 = 1 := by
    simpa only [Fin.sum_univ_two] using t.total_of_fintype
  rw [normalTriangleFace_formula, Complex.mem_slitPlane_iff]
  by_contra h
  push_neg at h
  fin_cases i <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h <;> rcases h with ⟨hRe, hIm⟩ <;> linarith

#print axioms normalTriangleFace_slitPlane
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
