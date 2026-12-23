module

public import HodgeLean.Foundations.Library.Representation.SupplierProperInertia

/-! Proper inertia for commuting subgroup actions with a nonscalar operator. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A nonscalar subgroup action moves every nonzero weight under some conjugation.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_nonscalar_weight_moves {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥)
    (hns : ∃ a : A, ¬ ∃ c : k, V.ρ (a : G) = c • LinearMap.id) :
    ∃ g : G, supplierConjugateWeight A χ g ≠ χ := by
  by_contra h
  have hfixed : ∀ g : G, supplierConjugateWeight A χ g = χ := by
    simpa only [not_exists, not_not] using h
  obtain ⟨a, ha⟩ := hns
  exact ha ⟨(χ a : k), supplier_fixed_weight_scalar V A χ hn hfixed a⟩

/-- A nonscalar action makes every joint weight space a proper subspace, so the
 inertia representation has smaller dimension.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_nonscalar_inertia_finrank_lt {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hns : ∃ a : A, ¬ ∃ c : k, V.ρ (a : G) = c • LinearMap.id) :
    Module.finrank k (supplierInertiaFDRep V A χ) < Module.finrank k V := by
  change Module.finrank k (supplierWeightSpace V.ρ A χ) < Module.finrank k V
  apply Submodule.finrank_lt
  intro ht
  obtain ⟨a, ha⟩ := hns
  apply ha
  refine ⟨(χ a : k), ?_⟩
  ext v
  change V.ρ (a : G) v = (χ a : k) • v
  apply (supplier_mem_weightSpace V.ρ A χ v).mp _ a
  rw [ht]
  trivial

/-- Commuting action operators and one nonscalar operator supply a proper simple inertia
 representation of smaller dimension, without a faithfulness assumption.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_proper_simple_inertia_of_action {k G : Type*}
    [Field k] [IsAlgClosed k] [Group G] (V : FDRep k G) [Simple V]
    (A : Subgroup G) [A.Normal]
    (hcomm : ∀ a b : A, Commute (V.ρ (a : G)) (V.ρ (b : G)))
    (hns : ∃ a : A, ¬ ∃ c : k, V.ρ (a : G) = c • LinearMap.id) :
    ∃ χ : A →* kˣ, supplierWeightSpace V.ρ A χ ≠ ⊥ ∧
      supplierWeightStabilizer A χ ≠ ⊤ ∧ Simple (supplierInertiaFDRep V A χ) ∧
      Module.finrank k (supplierInertiaFDRep V A χ) < Module.finrank k V := by
  let _ : Nontrivial V := supplier_simple_nontrivial V
  obtain ⟨χ, v, hv, hmem⟩ := supplier_exists_weight_of_commuting V.ρ A hcomm
  have hn : supplierWeightSpace V.ρ A χ ≠ ⊥ := by
    intro he
    rw [he] at hmem
    exact hv ((Submodule.mem_bot k).mp hmem)
  obtain ⟨g, hg⟩ := supplier_nonscalar_weight_moves V A χ hn hns
  exact ⟨χ, hn, supplier_weightStabilizer_ne_top A χ g hg,
    supplier_inertia_simple V A χ hn, supplier_nonscalar_inertia_finrank_lt V A χ hns⟩

end HodgeLean.Foundations.Program.G34Native
