module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightOrbit

/-! Fixed weights and the proper-inertia step for faithful actions. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- A nonzero weight fixed by all conjugations fills a simple representation.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(the invariant-weight case). -/
theorem supplier_fixed_weight_top {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥)
    (hfixed : ∀ g : G, supplierConjugateWeight A χ g = χ) :
    supplierWeightSpace V.ρ A χ = ⊤ := by
  let S : Subrepresentation V.ρ :=
    { toSubmodule := supplierWeightSpace V.ρ A χ
      apply_mem_toSubmodule := fun g v hv => by
        have h := supplier_weightSpace_conjugate V.ρ A χ g v hv
        rwa [hfixed g] at h }
  exact supplier_simple_subrepresentation V S hn

/-- A globally fixed nonzero weight makes the subgroup action scalar on the whole space.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_fixed_weight_scalar {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥)
    (hfixed : ∀ g : G, supplierConjugateWeight A χ g = χ) (a : A) :
    V.ρ a = (χ a : k) • LinearMap.id := by
  have ht := supplier_fixed_weight_top V A χ hn hfixed
  ext v
  change V.ρ a v = (χ a : k) • v
  apply (supplier_mem_weightSpace V.ρ A χ v).mp _ a
  rw [ht]
  trivial

/-- In a faithful simple action a noncentral normal subgroup cannot have a globally fixed
 nonzero weight.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(the proper-inertia argument). -/
theorem supplier_noncentral_weight_moves {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (hfaith : Function.Injective V.ρ)
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (hna : ¬ A ≤ Subgroup.center G) :
    ∃ g : G, supplierConjugateWeight A χ g ≠ χ := by
  by_contra h
  have hfixed : ∀ g : G, supplierConjugateWeight A χ g = χ := by
    simpa only [not_exists, not_not] using h
  have hscalar := supplier_fixed_weight_scalar V A χ hn hfixed
  apply hna
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hfaith
  rw [map_mul, map_mul, hscalar ⟨a, ha⟩]
  change V.ρ g ∘ₗ ((χ ⟨a, ha⟩ : k) • LinearMap.id) =
    ((χ ⟨a, ha⟩ : k) • LinearMap.id) ∘ₗ V.ρ g
  rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]

end HodgeLean.Foundations.Program.G34Native
