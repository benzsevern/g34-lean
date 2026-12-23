module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFiniteExponentialEquiv
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLiftBounds

@[expose] public section

/-! # Finite exponential coordinates for arbitrary pairwise-zero generators -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Arbitrary coefficients retain square-zero when every generator product vanishes. -/
theorem boundary_pairwise_zero_sum {k : ℕ} (N : Fin k → Module.End ℂ E)
    (hN : ∀ j l, N j * N l = 0) (w : Fin k → ℂ) :
    (∑ j, w j • N j) * (∑ j, w j • N j) = 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, hN, smul_zero, Finset.sum_const_zero]

/-- The positive exponential in principal logarithmic coordinates, followed
by the original period marking. The inverse uses the negative exponential.
Source: Schmid (4.12); G34 v1.5, Proposition 8.5. -/
def boundary_coordinateTransport {k : ℕ} (N : Fin k → Module.End ℂ E)
    (hN : ∀ j l, N j * N l = 0) (g : E ≃ₗ[ℂ] E) (u : Fin k → ℂ) : E ≃L[ℂ] E :=
  ((boundary_finiteExponentialEquiv
    (∑ j, Function.Periodic.invQParam 1 (u j) • N j)
    ⟨2, by simpa only [pow_two] using
      boundary_pairwise_zero_sum N hN (fun j ↦ Function.Periodic.invQParam 1 (u j))⟩).trans g).toContinuousLinearEquiv

/-- Positive real parts select precisely the strip in the retained period-plane equation.
Source: Schmid (4.12); Mathlib `Complex.abs_arg_lt_pi_div_two_iff`. -/
theorem boundary_principalLift_positive_strip {k : ℕ} (u : boundary_punctured k)
    (hu : ∀ j, 0 < (u.val j).re) (j : Fin k) :
    |(boundary_principalLift u j).re| < 1/4 := by
  change |(Function.Periodic.invQParam 1 (u.val j)).re| < 1/4
  rw [boundary_invQParam_re, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hu j))
  nlinarith [Real.pi_pos]

#print axioms boundary_pairwise_zero_sum
#print axioms boundary_coordinateTransport
#print axioms boundary_principalLift_positive_strip
end HodgeLean.Foundations.Program
