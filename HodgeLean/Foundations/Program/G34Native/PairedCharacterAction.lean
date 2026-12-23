module

public import HodgeLean.Foundations.Program.G34Native.CentralCharacterAction
public import HodgeLean.Foundations.Program.G34Native.ConjugateCharacter

@[expose] public section

/-! # The rational selector for a representation and its conjugate -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {G V W : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The sum of the two unnormalized character selectors, on the original target space.
Source: Serre, Linear Representations of Finite Groups, §6, rational character orbits. -/
def pairedCharacterAction (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    W →ₗ[ℂ] W := centralCharacterAction ρ τ + centralCharacterAction (HurwitzPrymRex_barRep ρ) τ

/-- The paired selector has exactly the conjugate-sum coefficients.
Source: Serre, §6; the character identity for a conjugate representation. -/
theorem pairedCharacterAction_sum (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    pairedCharacterAction ρ τ = ∑ g,
      (LinearMap.trace ℂ V (ρ g⁻¹) + star (LinearMap.trace ℂ V (ρ g⁻¹))) • τ g := by
  simp only [pairedCharacterAction, centralCharacterAction, conjugateRepresentation_trace,
    add_smul, Finset.sum_add_distrib]

/-- The rational character orbit kills all other complex irreducible constituents, in the
intertwiner direction required by `CurveFactorData.kills_other`.
Source: Serre, §§2.6, 6; character orthogonality. -/
theorem pairedCharacterAction_kills_other (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) [ρ.IsIrreducible] [τ.IsIrreducible]
    (h : ∀ f : Representation.IntertwiningMap τ ρ, f = 0)
    (hb : ∀ f : Representation.IntertwiningMap τ (HurwitzPrymRex_barRep ρ), f = 0) :
    pairedCharacterAction ρ τ = 0 := by
  rw [pairedCharacterAction, centralCharacterAction_eq_zero_of_reverse ρ τ h,
    centralCharacterAction_eq_zero_of_reverse (HurwitzPrymRex_barRep ρ) τ hb, add_zero]

/-- When the conjugate constituent is distinct, the original constituent has the usual
normalization by its dimension and group order.
Source: Serre, §§2.6, 6; Schur orthogonality. -/
theorem pairedCharacterAction_self (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (h : ∀ f : Representation.IntertwiningMap (HurwitzPrymRex_barRep ρ) ρ, f = 0) :
    (Module.finrank ℂ V : ℂ) • pairedCharacterAction ρ ρ =
      (Fintype.card G : ℂ) • LinearMap.id := by
  rw [pairedCharacterAction, centralCharacterAction_eq_zero (HurwitzPrymRex_barRep ρ) ρ h,
    add_zero]
  exact centralCharacterAction_self ρ

#print axioms pairedCharacterAction_sum
#print axioms pairedCharacterAction_kills_other
#print axioms pairedCharacterAction_self
end HodgeLean.Foundations.Program.G34Native
