module

public import HodgeLean.Foundations.Library.Representation.SupplierCoinductionTrace
public import HodgeLean.Foundations.Library.Representation.SupplierFiniteRepresentationModel
public import HodgeLean.Foundations.Library.Representation.SupplierVirtualCharacterRing

/-! Actual finite-dimensional representations realizing normalized induced characters. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers

/-- The finite coordinate model of subgroup coinduction, at the scalar field universe.
Source: Serre, Linear Representations of Finite Groups, §7.1–7.2. -/
def supplierCoinducedFDRep {k G : Type*} [Field k] [Group G] [Fintype G]
    (H : Subgroup G) (V : FDRep k H) : FDRep k G :=
  supplierFiniteRepresentationModel (Representation.coind H.subtype V.ρ)

/-- The actual finite-dimensional coinduction model realizes the normalized induced character.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_coinducedFDRep_character {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (V : FDRep k H) (g : G) :
    (supplierCoinducedFDRep H V).character g = papersIndCF H V.character g := by
  exact (supplier_finiteRepresentationModel_character
    (Representation.coind H.subtype V.ρ) g).trans (supplier_coinduction_character H V g)

/-- Induction of an actual subgroup character belongs to the ambient virtual-character ring.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §9.1. -/
theorem supplier_induced_character_mem_virtual {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (V : FDRep k H) :
    papersIndCF H V.character ∈ supplierVirtualCharacterRing k G := by
  have he : papersIndCF H V.character = (supplierCoinducedFDRep H V).character :=
    funext (fun g => (supplier_coinducedFDRep_character H V g).symm)
  rw [he]
  exact Submodule.subset_span ⟨_, rfl⟩

end HodgeLean.Foundations.Program.G34Native
