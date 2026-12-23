module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionNat
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionTransitivity

@[expose] public section

/-! Conjugacy invariance of natural induced coset counts. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The natural coset count of a class function is conjugacy invariant.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_inductionNat_conjugate {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [Fintype (Quotient (QuotientGroup.rightRel H))]
    (ψ : H → ℕ) (hψ : ∀ h y : H, ψ (y * h * y⁻¹) = ψ h) (g y : G) :
    supplierInductionNat H ψ (y * g * y⁻¹) = supplierInductionNat H ψ g := by
  apply Nat.cast_injective (R := ℚ)
  rw [← supplier_induction_natCast H ψ hψ, ← supplier_induction_natCast H ψ hψ]
  exact supplier_induction_conjugate H _ g y

end HodgeLean.Foundations.Program.G34Native
