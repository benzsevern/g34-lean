module

public import HodgeLean.Foundations.Program.G34Native.CharacterConvolution
public import HodgeLean.Foundations.Program.G34Native.PrintedPairedSelector

@[expose] public section

/-! # The convolution normalization for the printed rational character pair -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two inequivalent irreducible characters of the same degree have a paired convolution
with the same dimension normalization.
Source: Serre, Linear Representations of Finite Groups, §§2.6, 6. -/
theorem paired_inverseCharacter_convolution {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    [ρ.IsIrreducible] [τ.IsIrreducible] (d : ℕ)
    (hρ : Module.finrank ℂ V = d) (hτ : Module.finrank ℂ W = d)
    (h : ∀ f : Representation.IntertwiningMap ρ τ, f = 0)
    (h' : ∀ f : Representation.IntertwiningMap τ ρ, f = 0) (g : G) :
    (d : ℂ) * (∑ k,
      (LinearMap.trace ℂ V (ρ k⁻¹) + LinearMap.trace ℂ W (τ k⁻¹)) *
      (LinearMap.trace ℂ V (ρ (k⁻¹ * g)⁻¹) +
        LinearMap.trace ℂ W (τ (k⁻¹ * g)⁻¹))) =
      (Fintype.card G : ℂ) *
        (LinearMap.trace ℂ V (ρ g⁻¹) + LinearMap.trace ℂ W (τ g⁻¹)) := by
  have h₁ := inverseCharacter_convolution_self ρ g
  have h₂ := inverseCharacter_convolution_self τ g
  rw [hρ] at h₁
  rw [hτ] at h₂
  simp only [add_mul, mul_add, Finset.sum_add_distrib,
    inverseCharacter_convolution_zero ρ τ h g,
    inverseCharacter_convolution_zero τ ρ h' g, add_zero, zero_add, mul_zero, h₁, h₂]

local instance pairedConvolutionIrreducible : printedRepresentation.IsIrreducible :=
  printedRepresentation_irreducible

/-- The original reflection representation has no map to its conjugate.
Source: Serre, §§2.2, 2.6; distinct central scalar characters. -/
theorem printed_intertwinerBar_zero
    (f : Representation.IntertwiningMap printedRepresentation
      (HurwitzPrymRex_barRep printedRepresentation)) : f = 0 :=
  intertwiner_zero_of_scalar _ _ printedQuadraticScalar _ _
    printedOmega_ne_conjugate printedRepresentation_scalar printedBarRepresentation_scalar f

/-- The printed rational inverse character pair has convolution normalization six.
Source: Serre, §§2.6, 6; the two distinct degree-six reflection constituents. -/
theorem printedCharacterPair_convolution (g : PrintedReflectionGroup) :
    (6 : ℂ) * (∑ k,
      (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k⁻¹) +
        star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k⁻¹))) *
      (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation (k⁻¹ * g)⁻¹) +
        star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation (k⁻¹ * g)⁻¹)))) =
      (Fintype.card PrintedReflectionGroup : ℂ) *
        (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹) +
          star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹))) := by
  have hd : Module.finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  have hb : Module.finrank ℂ (HurwitzPrymRex_Bar (Fin 6 → ℂ)) = 6 :=
    (HurwitzPrymRex_Bar.finrank_eq (V := Fin 6 → ℂ)).trans hd
  simpa only [conjugateRepresentation_trace, Nat.cast_ofNat] using
    paired_inverseCharacter_convolution printedRepresentation
      (HurwitzPrymRex_barRep printedRepresentation) 6 hd hb
      printed_intertwinerBar_zero printedBar_intertwiner_zero g

#print axioms paired_inverseCharacter_convolution
#print axioms printed_intertwinerBar_zero
#print axioms printedCharacterPair_convolution
end HodgeLean.Foundations.Program.G34Native
