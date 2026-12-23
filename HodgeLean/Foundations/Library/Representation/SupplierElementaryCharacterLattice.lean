module

public import HodgeLean.Foundations.Library.Representation.SupplierInducedSimpleLattice
public import HodgeLean.Foundations.Library.Representation.SupplierInducedPrimeValues

/-! The actual integer lattice induced from elementary subgroups. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The integer character lattice induced from elementary subgroups with the retained
 internal cyclic-times-prime-group presentation.
Source: Serre, Linear Representations of Finite Groups, §10.1 and §10.3. -/
def supplierElementaryCharacterLattice (k G : Type*) [Field k] [Group G] [Fintype G] :
    Submodule ℤ (G → k) :=
  supplierInducedCharacterLattice k G {H | ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup H,
    IsCyclic C ∧ IsPGroup p P ∧ Nat.Coprime (Nat.card C) p ∧ Nonempty (C × P ≃* H)}

end HodgeLean.Foundations.Program.G34Native
