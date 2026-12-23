module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionCosetSums

@[expose] public section

/-! Natural-valued coset counts for induced class functions. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The coset count attached to a natural-valued subgroup function. -/
def supplierInductionNat {G : Type*} [Group G] (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (ψ : H → ℕ) (g : G) : ℕ :=
  ∑ q : Quotient (QuotientGroup.rightRel H),
    if hz : q.out * g * q.out⁻¹ ∈ H then ψ ⟨_, hz⟩ else 0

/-- A natural-valued class function induces to the cast of its coset count.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_natCast {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    [Fintype (Quotient (QuotientGroup.rightRel H))] (ψ : H → ℕ)
    (hψ : ∀ h y : H, ψ (y * h * y⁻¹) = ψ h) (g : G) :
    papersIndCF H (fun h => (ψ h : k)) g = (supplierInductionNat H ψ g : k) := by
  rw [supplier_induction_rightCoset_sum H _ (fun h y => congrArg Nat.cast (hψ h y))]
  unfold supplierInductionNat
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs <;> simp

end HodgeLean.Foundations.Program.G34Native
