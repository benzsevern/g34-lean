module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightProjection
public import HodgeLean.Foundations.Library.Representation.SupplierWeightStabilizer
public import HodgeLean.Foundations.Library.Representation.SupplierAverageConjugates

/-! Averaging a joint weight projection. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
attribute [local instance] Classical.propDecidable

/-- On the original weight a conjugated weight projection is the identity precisely for
 elements of the inertia subgroup, and vanishes otherwise.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_conjugate_projection_on_weight {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (g : G)
    (w : supplierWeightSpace V.ρ A χ) :
    (V.ρ g * ((supplierWeightSpace V.ρ A χ).subtype.comp
      (supplierWeightProjection V A χ hn)) * V.ρ g⁻¹) w =
      if g ∈ supplierWeightStabilizer A χ then (w : V) else 0 := by
  classical
  change V.ρ g ((supplierWeightProjection V A χ hn (V.ρ g⁻¹ w) :
    supplierWeightSpace V.ρ A χ) : V) = _
  by_cases hg : g ∈ supplierWeightStabilizer A χ
  · rw [if_pos hg]
    have hi : supplierConjugateWeight A χ g⁻¹ = χ :=
      (supplierWeightStabilizer A χ).inv_mem hg
    have hv := supplier_weightSpace_conjugate V.ρ A χ g⁻¹ w w.property
    rw [hi] at hv
    rw [supplier_weightProjection_self V A χ hn ⟨V.ρ g⁻¹ w, hv⟩]
    change (V.ρ g * V.ρ g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  · rw [if_neg hg]
    have hi : supplierConjugateWeight A χ g⁻¹ ≠ χ := by
      intro he
      apply hg
      have hm := (supplierWeightStabilizer A χ).inv_mem he
      simpa only [inv_inv] using hm
    rw [supplier_weightProjection_other V A χ hn (supplierConjugateWeight A χ g⁻¹) hi
      (V.ρ g⁻¹ w) (supplier_weightSpace_conjugate V.ρ A χ g⁻¹ w w.property)]
    exact map_zero _

/-- Summing conjugated weight projections acts on the original weight by the order of
 its inertia subgroup.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §8.5. -/
theorem supplier_sum_projection_on_weight {k G : Type*} [Field k] [Group G] [Fintype G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥)
    [Fintype (supplierWeightStabilizer A χ)] (w : supplierWeightSpace V.ρ A χ) :
    (∑ g : G, V.ρ g * ((supplierWeightSpace V.ρ A χ).subtype.comp
      (supplierWeightProjection V A χ hn)) * V.ρ g⁻¹) w =
      (Fintype.card (supplierWeightStabilizer A χ) : k) • (w : V) := by
  classical
  simp only [LinearMap.sum_apply, supplier_conjugate_projection_on_weight V A χ hn]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, ← Fintype.card_subtype, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

/-- On a simple representation the sum of conjugated weight projections is the inertia
 subgroup order times the identity operator.
Source: Serre, Linear Representations of Finite Groups, §2.2 and §8.5. -/
theorem supplier_sum_weight_projections {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] (V : FDRep k G) [Simple V]
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) [Fintype (supplierWeightStabilizer A χ)] :
    (∑ g : G, V.ρ g * ((supplierWeightSpace V.ρ A χ).subtype.comp
      (supplierWeightProjection V A χ hn)) * V.ρ g⁻¹) =
      (Fintype.card (supplierWeightStabilizer A χ) : k) • LinearMap.id := by
  let P := (supplierWeightSpace V.ρ A χ).subtype.comp (supplierWeightProjection V A χ hn)
  let S := ∑ g : G, V.ρ g * P * V.ρ g⁻¹
  let F : Representation.IntertwiningMap V.ρ V.ρ :=
    ⟨S, fun h => (supplier_sum_conjugates_commute V.ρ P h).eq⟩
  obtain ⟨c, hc⟩ := supplier_simple_intertwining_scalar V F
  have he : S = c • LinearMap.id := congrArg Representation.IntertwiningMap.toLinearMap hc
  obtain ⟨w, hw, hwn⟩ := (supplierWeightSpace V.ρ A χ).ne_bot_iff.mp hn
  have hval := supplier_sum_projection_on_weight V A χ hn ⟨w, hw⟩
  change S w = _ at hval
  rw [he] at hval
  have hce : c = (Fintype.card (supplierWeightStabilizer A χ) : k) :=
    smul_left_injective k hwn hval
  exact he.trans (congrArg (fun d : k => d • (LinearMap.id : Module.End k V)) hce)

end HodgeLean.Foundations.Program.G34Native
