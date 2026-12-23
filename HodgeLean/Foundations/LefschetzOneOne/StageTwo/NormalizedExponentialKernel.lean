module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Maps.Basic

@[expose] public section

/-! Literal continuous integer lifts of the normalized scalar exponential kernel. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A continuous function in the normalized exponential kernel is an actual continuous integer-valued function.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem normalizedExp_kernel_integer_lift {T : Type} [TopologicalSpace T]
    (f : T → ℂ) (hf : Continuous f)
    (hexp : ∀ x, Complex.exp ((2 * Real.pi * Complex.I) * f x) = 1) :
    ∃ n : T → ℤ, Continuous n ∧ ∀ x, f x = (n x : ℂ) := by
  choose n hn using fun x => Complex.exp_eq_one_iff.mp (hexp x)
  have hk : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfn (x : T) : f x = (n x : ℂ) := by
    apply mul_left_cancel₀ hk
    simpa only [mul_comm] using hn x
  refine ⟨n, ?_, hfn⟩
  apply Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
  have he : (fun x => (n x : ℂ)) = f := funext (fun x => (hfn x).symm)
  simpa only [Function.comp_def, he] using hf

#print axioms normalizedExp_kernel_integer_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
