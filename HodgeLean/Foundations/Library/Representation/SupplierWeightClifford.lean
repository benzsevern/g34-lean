module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightIndependence
public import HodgeLean.Foundations.Library.Representation.SupplierWeightStabilizer
public import HodgeLean.Foundations.Library.Representation.SupplierOrbitSpan

/-! The invariant-subspace argument for inertia weight spaces. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A nonzero inertia-invariant subspace of a weight space is the whole weight space.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(the simplicity of the inertia representation). -/
theorem supplier_inertia_invariant_subspace {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (U : Submodule k V) (hU : U ≤ supplierWeightSpace V.ρ A χ) (hnU : U ≠ ⊥)
    (hstable : ∀ g : supplierWeightStabilizer A χ, ∀ v ∈ U, V.ρ (g : G) v ∈ U) :
    U = supplierWeightSpace V.ρ A χ := by
  classical
  let R : Submodule k V := ⨆ (ψ : A →* kˣ) (_ : ψ ≠ χ), supplierWeightSpace V.ρ A ψ
  have hdis : Disjoint (supplierWeightSpace V.ρ A χ) R :=
    (iSupIndep_def.mp (supplier_weightSpaces_independent V.ρ A)) χ
  have hmaps (g : G) : U.map (V.ρ g) ≤ U ⊔ R := by
    by_cases hg : g ∈ supplierWeightStabilizer A χ
    · rintro _ ⟨v, hv, rfl⟩
      exact (show U ≤ U ⊔ R from le_sup_left) (hstable ⟨g, hg⟩ v hv)
    · have hne : supplierConjugateWeight A χ g ≠ χ := hg
      have hw : U.map (V.ρ g) ≤ supplierWeightSpace V.ρ A (supplierConjugateWeight A χ g) := by
        rintro _ ⟨v, hv, rfl⟩
        exact supplier_weightSpace_conjugate V.ρ A χ g v (hU hv)
      apply hw.trans
      apply le_sup_of_le_right
      exact le_iSup_of_le _ (le_iSup_of_le hne le_rfl)
  have hspan := supplier_simple_orbitSpan V U hnU
  have hwhole : (⊤ : Submodule k V) ≤ U ⊔ R := by
    rw [← hspan]
    change (⨆ g : G, U.map (V.ρ g)) ≤ U ⊔ R
    exact iSup_le hmaps
  have hW : supplierWeightSpace V.ρ A χ ≤ U ⊔ R := le_top.trans hwhole
  apply le_antisymm hU
  have heq : supplierWeightSpace V.ρ A χ = U := by
    calc
      _ = (U ⊔ R) ⊓ supplierWeightSpace V.ρ A χ := (inf_eq_right.mpr hW).symm
      _ = U ⊔ R ⊓ supplierWeightSpace V.ρ A χ := sup_inf_assoc_of_le R hU
      _ = U := by rw [hdis.symm.eq_bot, sup_bot_eq]
  exact le_of_eq heq

end HodgeLean.Foundations.Program.G34Native
