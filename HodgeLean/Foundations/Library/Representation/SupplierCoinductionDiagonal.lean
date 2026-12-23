module

public import HodgeLean.Foundations.Library.Representation.SupplierCoinductionProjection

@[expose] public section

/-! Diagonal entries of the subgroup averaging operator. -/
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A translation contributes to a diagonal block precisely when its subgroup factor is
 the inverse conjugate of the translating element.
Source: Serre, Linear Representations of Finite Groups, §7.2, induced character formula. -/
theorem supplier_translation_fixed_iff {G : Type*} [Group G] (h x g : G) :
    h * x * g = x ↔ x * g * x⁻¹ = h⁻¹ := by
  constructor
  · intro he
    apply mul_left_cancel (a := h)
    calc
      h * (x * g * x⁻¹) = (h * x * g) * x⁻¹ := by group
      _ = h * h⁻¹ := by rw [he]; simp
  · intro he
    calc
      h * x * g = h * (x * g * x⁻¹) * x := by group
      _ = x := by rw [he]; simp

/-- The diagonal sum in the averaging operator has a single contribution when the conjugate
 lies in the subgroup, and no contribution otherwise.
Source: Serre, Linear Representations of Finite Groups, §7.2. -/
theorem supplier_coinduction_diagonal_sum {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) [Fintype H] (V : FDRep k H) (x g : G) (v : V) :
    (∑ h : H, V.ρ h⁻¹ ((Pi.single x v : G → V) ((h : G) * x * g))) =
      if hz : x * g * x⁻¹ ∈ H then V.ρ ⟨_, hz⟩ v else 0 := by
  classical
  by_cases hz : x * g * x⁻¹ ∈ H
  · rw [dif_pos hz]
    let z : H := ⟨x * g * x⁻¹, hz⟩
    let h0 := z⁻¹
    have h0x : (h0 : G) * x * g = x :=
      (supplier_translation_fixed_iff (h0 : G) x g).mpr (by simp only [h0, Subgroup.coe_inv, inv_inv]; rfl)
    rw [Finset.sum_eq_single h0]
    · rw [h0x, Pi.single_eq_same]
      simp only [h0, inv_inv]
      rfl

    · intro h _ hh
      have hne : (h : G) * x * g ≠ x := by
        intro he
        apply hh
        apply Subtype.ext
        apply inv_injective
        simpa only [h0, Subgroup.coe_inv, inv_inv] using
          ((supplier_translation_fixed_iff (h : G) x g).mp he).symm
      rw [Pi.single_eq_of_ne hne, map_zero]
    · intro he
      exact (he (Finset.mem_univ h0)).elim
  · rw [dif_neg hz]
    apply Finset.sum_eq_zero
    intro h _
    have hne : (h : G) * x * g ≠ x := by
      intro he
      apply hz
      rw [(supplier_translation_fixed_iff (h : G) x g).mp he]
      exact H.inv_mem h.property
    rw [Pi.single_eq_of_ne hne, map_zero]

end HodgeLean.Foundations.Program.G34Native
