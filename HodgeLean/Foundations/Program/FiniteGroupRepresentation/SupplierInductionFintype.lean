module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionOperations

@[expose] public section

/-! Independence of the normalized induction formula from finite enumerations. -/
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers

/-- Changing the finite enumeration of the subgroup does not change induction as a function.
Source: Mathlib, Subsingleton (Fintype H); Serre, §7.2. -/
theorem supplier_induction_fintype_irrel {k G : Type*} [Field k] [Group G] [Fintype G]
    (H : Subgroup G) (i j : Fintype H) (ψ : H → k) :
    @papersIndCF k G _ _ _ H i ψ = @papersIndCF k G _ _ _ H j ψ := by
  cases Subsingleton.elim i j
  rfl

end HodgeLean.Foundations.Program.G34Native
