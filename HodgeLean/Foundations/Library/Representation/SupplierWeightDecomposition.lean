module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightIndependence
public import HodgeLean.Foundations.Library.Representation.SupplierWeightOrbit

/-! The full joint weight decomposition of a simple representation with a nonzero weight. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- One nonzero weight of a normal subgroup in a simple representation makes all weights span.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_simple_weights_span {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) :
    (⨆ ψ : A →* kˣ, supplierWeightSpace V.ρ A ψ) = ⊤ := by
  apply top_unique
  have hspan := supplier_simple_orbitSpan V (supplierWeightSpace V.ρ A χ) hn
  rw [← hspan]
  change (⨆ g : G, (supplierWeightSpace V.ρ A χ).map (V.ρ g)) ≤ _
  apply iSup_le
  intro g
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.mem_iSup_of_mem (supplierConjugateWeight A χ g)
    (supplier_weightSpace_conjugate V.ρ A χ g v hv)

/-- The literal joint weight spaces give a direct-sum linear equivalence.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16;
Mathlib, iSupIndep.linearEquiv. -/
def supplierWeightDecomposition {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) :
    (Π₀ ψ : A →* kˣ, supplierWeightSpace V.ρ A ψ) ≃ₗ[k] V := by
  classical
  exact (supplier_weightSpaces_independent V.ρ A).linearEquiv
    (supplier_simple_weights_span V A χ hn)

end HodgeLean.Foundations.Program.G34Native
