module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCoinducedCharacter
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionOperations

@[expose] public section

/-! The regular character from the actual trivial-subgroup coinduction model. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable

/-- The actual regular representation has degree the group order and character zero away
 from the identity.
Source: Serre, Linear Representations of Finite Groups, §2.4 and §7.2. -/
theorem supplier_regular_character {k G : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    (g : G) :
    (supplierCoinducedFDRep (⊥ : Subgroup G)
      (FDRep.of (Representation.trivial k (⊥ : Subgroup G) k))).character g =
      if g = 1 then (Fintype.card G : k) else 0 := by
  classical
  by_cases hg : g = 1
  · subst g
    rw [supplier_coinducedFDRep_character, supplier_induction_one, FDRep.char_one, if_pos rfl]
    simp [FDRep.of]
  · rw [supplier_coinducedFDRep_character, if_neg hg]
    have hno (x : G) : x * g * x⁻¹ ∉ (⊥ : Subgroup G) := by
      intro he
      have he' : x * g * x⁻¹ = 1 := he
      have hh := congrArg (fun y : G => x⁻¹ * y * x) he'
      apply hg
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, inv_mul_cancel, mul_one, one_mul] using hh
    simp only [papersIndCF, dif_neg (hno _), Finset.sum_const_zero, mul_zero]

end HodgeLean.Foundations.Program.G34Native
