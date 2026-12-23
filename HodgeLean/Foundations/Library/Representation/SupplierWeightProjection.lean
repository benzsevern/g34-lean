module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightDecomposition
public import Mathlib.LinearAlgebra.Projection

/-! Projection to one weight along the sum of the other weights. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A nonzero weight in a simple representation has the other weights as a complement.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_weight_isCompl {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) :
    IsCompl (supplierWeightSpace V.ρ A χ)
      (⨆ (ψ : A →* kˣ) (_ : ψ ≠ χ), supplierWeightSpace V.ρ A ψ) := by
  classical
  refine ⟨iSupIndep_def.mp (supplier_weightSpaces_independent V.ρ A) χ, ?_⟩
  apply codisjoint_iff.mpr
  apply top_unique
  rw [← supplier_simple_weights_span V A χ hn]
  apply iSup_le
  intro ψ
  by_cases he : ψ = χ
  · subst ψ
    exact le_sup_left
  · apply le_trans _ le_sup_right
    exact le_iSup_of_le ψ (le_iSup (fun (_ : ψ ≠ χ) => supplierWeightSpace V.ρ A ψ) he)

/-- Projection onto a specified nonzero weight along all the other weights.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
def supplierWeightProjection {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) :
    V →ₗ[k] supplierWeightSpace V.ρ A χ :=
  (supplierWeightSpace V.ρ A χ).projectionOnto
    (⨆ (ψ : A →* kˣ) (_ : ψ ≠ χ), supplierWeightSpace V.ρ A ψ)
    (supplier_weight_isCompl V A χ hn)

/-- The weight projection is the identity on its specified weight space.
Source: Mathlib, Submodule.projectionOnto_apply_left. -/
theorem supplier_weightProjection_self {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (v : supplierWeightSpace V.ρ A χ) :
    supplierWeightProjection V A χ hn v = v :=
  Submodule.projectionOnto_apply_left _ v

/-- The weight projection vanishes on every distinct weight space.
Source: Mathlib, Submodule.projectionOnto_apply_of_mem_right. -/
theorem supplier_weightProjection_other {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (ψ : A →* kˣ) (hne : ψ ≠ χ)
    (v : V) (hv : v ∈ supplierWeightSpace V.ρ A ψ) :
    supplierWeightProjection V A χ hn v = 0 := by
  apply Submodule.projectionOnto_apply_of_mem_right
  exact Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hne hv)

end HodgeLean.Foundations.Program.G34Native
