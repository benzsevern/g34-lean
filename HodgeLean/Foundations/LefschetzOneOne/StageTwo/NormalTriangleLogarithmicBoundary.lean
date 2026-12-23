module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalTriangleBranches
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexLogUpperNegation

@[expose] public section

noncomputable section
open Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual logarithmic cocycle has positive value one on the alternating boundary of the fixed standard normal triangle; reversing its sign or doubling its scale changes this value.
Source: HodgeConjecture standardFaceMap; Voisin I, Theorem 11.31. -/
theorem normalTriangle_logarithmic_boundary :
    logarithmicSimplexValue (normalTriangleFace 0) (ContinuousMap.id _) -
      logarithmicSimplexValue (normalTriangleFace 1) (ContinuousMap.id _) +
      logarithmicSimplexValue (normalTriangleFace 2) (ContinuousMap.id _) = 1 := by
  have h (i : Fin 3) := logarithmicSimplexValue_rotated (normalTriangleFace i)
    (![-1, 1, 1] i : ℂ) (by fin_cases i <;> norm_num)
    (normalTriangleFace_slitPlane i) (ContinuousMap.id _)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [normalTriangleFace_formula] at h0 h1 h2
  rw [h0, h1, h2, ← map_sub, ← map_add]
  have hn : Complex.log (-1 - Complex.I) =
      Complex.log (1 + Complex.I) - (Real.pi : ℂ) * Complex.I := by
    convert complexLog_neg_im_pos (z := 1 + Complex.I) (by norm_num) using 1 <;> ring
  have hv : (Complex.log (1 + Complex.I) - Complex.log (-Complex.I)) /
      (2 * Real.pi * Complex.I) -
      Complex.log (-1 - Complex.I) / (2 * Real.pi * Complex.I) +
      Complex.log Complex.I / (2 * Real.pi * Complex.I) = (1 : ℂ) := by
    rw [hn, Complex.log_neg_I, Complex.log_I]
    push_cast
    field_simp
    <;> ring
  rw [show Complex.I + 1 = 1 + Complex.I from add_comm _ _, hv]
  simpa using rationalComplexRetraction_rat 1

#print axioms normalTriangle_logarithmic_boundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
