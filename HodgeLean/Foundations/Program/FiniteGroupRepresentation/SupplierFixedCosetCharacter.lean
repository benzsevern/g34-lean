module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionNat
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-! The trivial induced character counts fixed cosets. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- Inversion of cosets identifies the conjugate-membership condition with a fixed point.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_rightCoset_fixed_iff {G : Type*} [Group G] (H : Subgroup G)
    (a : G) (q : Quotient (QuotientGroup.rightRel H)) :
    a • (QuotientGroup.quotientRightRelEquivQuotientLeftRel H q) =
      QuotientGroup.quotientRightRelEquivQuotientLeftRel H q ↔
      q.out * a * q.out⁻¹ ∈ H := by
  conv_lhs => rw [← Quotient.out_eq' q]
  change (a • (QuotientGroup.mk q.out⁻¹ : G ⧸ H) = QuotientGroup.mk q.out⁻¹) ↔ _
  rw [MulAction.Quotient.smul_mk]
  change QuotientGroup.mk (a * q.out⁻¹) = QuotientGroup.mk q.out⁻¹ ↔ _
  rw [QuotientGroup.eq]
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  have he : q.out * (a⁻¹ * q.out⁻¹) = (q.out * (a * q.out⁻¹))⁻¹ := by group
  rw [he, H.inv_mem_iff]

/-- The normalized induction of the trivial character is the number of fixed left cosets.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_trivial_fixedCosets {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) (a : G) :
    papersIndCF H (fun _ => (1 : k)) a =
      (Nat.card {q : G ⧸ H // a • q = q} : k) := by
  rw [supplier_induction_rightCoset_sum H _ (fun _ _ => rfl)]
  let he : {q : Quotient (QuotientGroup.rightRel H) // q.out * a * q.out⁻¹ ∈ H} ≃
      {q : G ⧸ H // a • q = q} :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).subtypeEquiv
    (fun q => (supplier_rightCoset_fixed_iff H a q).symm)
  rw [← Nat.card_congr he]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]

end HodgeLean.Foundations.Program.G34Native
