module

public import HodgeLean.Foundations.Library.Representation.SupplierOrbitSpan
public import HodgeLean.Foundations.Library.Representation.SupplierWeightExistence

/-! Weight-space orbits in simple representations. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A simple representation has a nonzero subgroup weight whose translates span the whole space.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_simple_weight_orbit {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [IsMulCommutative A] :
    ∃ χ : A →* kˣ, supplierWeightSpace V.ρ A χ ≠ ⊥ ∧
      (supplierOrbitSpan V.ρ (supplierWeightSpace V.ρ A χ)).toSubmodule = ⊤ := by
  let _ : Nontrivial V := supplier_simple_nontrivial V
  obtain ⟨χ, v, hv, hw⟩ := supplier_exists_weight V.ρ A
  have hn : supplierWeightSpace V.ρ A χ ≠ ⊥ := by
    intro hz
    rw [hz] at hw
    exact hv ((Submodule.mem_bot k).mp hw)
  exact ⟨χ, hn, supplier_simple_orbitSpan V _ hn⟩

end HodgeLean.Foundations.Program.G34Native
