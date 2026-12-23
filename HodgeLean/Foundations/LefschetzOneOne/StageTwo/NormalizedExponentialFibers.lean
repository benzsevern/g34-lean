module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! Literal integer deck translations of the normalized complex exponential. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Two normalized exponential values agree exactly when their arguments differ by an integer.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem normalizedExp_eq_iff (z w : ℂ) :
    Complex.exp ((2 * Real.pi * Complex.I) * z) =
      Complex.exp ((2 * Real.pi * Complex.I) * w) ↔ ∃ n : ℤ, z = w + (n : ℂ) := by
  have hk : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ hk ?_⟩
    calc
      _ = (2 * Real.pi * Complex.I) * w + (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = _ := by ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

#print axioms normalizedExp_eq_iff
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
