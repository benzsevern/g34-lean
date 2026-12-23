module

public import HodgeLean.Foundations.Program.G34Native.CentralCharacterAction

@[expose] public section

/-! # Character convolution identities before choosing a period representation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {G V W : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Convolution of inverse characters is a trace of the central selector.
Source: Serre, Linear Representations of Finite Groups, §§2.6, 6. -/
theorem inverseCharacter_convolution (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) (g : G) :
    (∑ h, LinearMap.trace ℂ V (ρ h⁻¹) *
      LinearMap.trace ℂ W (τ (h⁻¹ * g)⁻¹)) =
      LinearMap.trace ℂ W (τ g⁻¹ * centralCharacterAction ρ τ) := by
  simp only [centralCharacterAction, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, mul_inv_rev, inv_inv, ← map_mul]

/-- Character orthogonality gives a convolution idempotent with its integer normalization.
Source: Serre, §§2.6, 6; Schur orthogonality. -/
theorem inverseCharacter_convolution_self (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (g : G) :
    (Module.finrank ℂ V : ℂ) *
      (∑ h, LinearMap.trace ℂ V (ρ h⁻¹) *
        LinearMap.trace ℂ V (ρ (h⁻¹ * g)⁻¹)) =
      (Fintype.card G : ℂ) * LinearMap.trace ℂ V (ρ g⁻¹) := by
  rw [inverseCharacter_convolution]
  have he := congrArg (fun A : V →ₗ[ℂ] V ↦ LinearMap.trace ℂ V (ρ g⁻¹ * A))
    (centralCharacterAction_self ρ)
  simpa only [mul_smul_comm, map_smul, smul_eq_mul, mul_one,
    show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl] using he

/-- Inequivalent irreducible characters have zero convolution.
Source: Serre, §§2.6, 6; character orthogonality. -/
theorem inverseCharacter_convolution_zero (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) [τ.IsIrreducible]
    (h : ∀ f : Representation.IntertwiningMap ρ τ, f = 0) (g : G) :
    (∑ k, LinearMap.trace ℂ V (ρ k⁻¹) *
      LinearMap.trace ℂ W (τ (k⁻¹ * g)⁻¹)) = 0 := by
  rw [inverseCharacter_convolution, centralCharacterAction_eq_zero ρ τ h, mul_zero, map_zero]

#print axioms inverseCharacter_convolution
#print axioms inverseCharacter_convolution_self
#print axioms inverseCharacter_convolution_zero
end HodgeLean.Foundations.Program.G34Native
