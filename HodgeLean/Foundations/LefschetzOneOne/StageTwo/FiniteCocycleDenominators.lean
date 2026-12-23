module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FiniteDualDenominators

@[expose] public section

/-! Denominator multiplication retains the integral cocycle equation. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Clearing denominators of a rational cocycle retains its vanishing on boundaries.
Source: Hatcher, Algebraic Topology, §3.A, change of coefficients. -/
theorem finite_cocycle_denominators {ι M P : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℤ M] [AddCommGroup P] [Module ℤ P]
    (b : Module.Basis ι ℤ M) (d : P →ₗ[ℤ] M) (φ : M →ₗ[ℤ] ℚ)
    (hφ : φ.comp d = 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ ψ : M →ₗ[ℤ] ℤ,
      ψ.comp d = 0 ∧ ∀ m, (ψ m : ℚ) = N • φ m := by
  obtain ⟨N, hN, ψ, hψ⟩ := finite_dual_denominators b φ
  refine ⟨N, hN, ψ, ?_, hψ⟩
  apply LinearMap.ext
  intro p
  apply Int.cast_injective (α := ℚ)
  change (ψ (d p) : ℚ) = (0 : ℚ)
  rw [hψ]
  have hp : φ (d p) = 0 := LinearMap.congr_fun hφ p
  rw [hp, smul_zero]

#print axioms finite_cocycle_denominators
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
