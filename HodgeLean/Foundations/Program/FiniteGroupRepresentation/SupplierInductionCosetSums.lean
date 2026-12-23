module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierRightCosetSums
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionOperations

@[expose] public section

/-! Normalized induction as a sum over right cosets. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Induction of a subgroup class function is the sum of its zero extension over chosen
 right-coset representatives, with the subgroup-order factor canceled.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_rightCoset_sum {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    [Fintype (Quotient (QuotientGroup.rightRel H))] (ψ : H → k)
    (hψ : ∀ h y : H, ψ (y * h * y⁻¹) = ψ h) (g : G) :
    papersIndCF H ψ g = ∑ q : Quotient (QuotientGroup.rightRel H),
      if hz : q.out * g * q.out⁻¹ ∈ H then ψ ⟨_, hz⟩ else 0 := by
  classical
  let F : G → k := fun x => if hz : x * g * x⁻¹ ∈ H then ψ ⟨_, hz⟩ else 0
  have hF (h : H) (x : G) : F ((h : G) * x) = F x := by
    dsimp only [F]
    have he : ((h : G) * x) * g * ((h : G) * x)⁻¹ =
        (h : G) * (x * g * x⁻¹) * (h : G)⁻¹ := by group
    rw [he]
    have hmem : (h : G) * (x * g * x⁻¹) * (h : G)⁻¹ ∈ H ↔ x * g * x⁻¹ ∈ H :=
      (H.mul_mem_cancel_right (H.inv_mem h.property)).trans (H.mul_mem_cancel_left h.property)
    by_cases hz : x * g * x⁻¹ ∈ H
    · rw [dif_pos (hmem.mpr hz), dif_pos hz]
      exact hψ ⟨_, hz⟩ h
    · rw [dif_neg (fun he => hz (hmem.mp he)), dif_neg hz]
  unfold papersIndCF
  change (Fintype.card H : k)⁻¹ * (∑ x : G, F x) =
    ∑ q : Quotient (QuotientGroup.rightRel H), F q.out
  rw [supplier_sum_rightCosets H F hF]
  simp only [nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end HodgeLean.Foundations.Program.G34Native
