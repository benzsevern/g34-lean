module

public import HodgeLean.Foundations.Library.Representation.SupplierInertiaTrace
public import HodgeLean.Foundations.Library.Representation.SupplierWeightAverage

/-! The character identity for the actual inertia weight representation. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Classical.propDecidable

/-- The character sum for inertia induction has the exact subgroup-order factor.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §8.5. -/
theorem supplier_inertia_character_sum {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] (V : FDRep k G) [Simple V]
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) [Fintype (supplierWeightStabilizer A χ)] (g : G) :
    (Fintype.card (supplierWeightStabilizer A χ) : k) * V.character g =
      ∑ x : G, if hx : x * g * x⁻¹ ∈ supplierWeightStabilizer A χ then
        (supplierInertiaFDRep V A χ).character ⟨_, hx⟩ else 0 := by
  classical
  let P := (supplierWeightSpace V.ρ A χ).subtype.comp (supplierWeightProjection V A χ hn)
  have ht (x : G) : LinearMap.trace k V (V.ρ g * (V.ρ x * P * V.ρ x⁻¹)) =
      LinearMap.trace k V (V.ρ (x⁻¹ * g * x) * P) := by
    rw [← mul_assoc, LinearMap.trace_mul_cycle k]
    simp only [map_mul, mul_assoc]
  have hs := supplier_sum_weight_projections V A χ hn
  have he := congrArg (fun T : Module.End k V => LinearMap.trace k V (V.ρ g * T)) hs
  change LinearMap.trace k V (V.ρ g * (∑ x : G, V.ρ x * P * V.ρ x⁻¹)) = _ at he
  have hr : V.ρ g * ((Fintype.card (supplierWeightStabilizer A χ) : k) • LinearMap.id) =
      (Fintype.card (supplierWeightStabilizer A χ) : k) • V.ρ g := by
    change (V.ρ g).comp (_ • LinearMap.id) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id]
  simp only [Finset.mul_sum, map_sum, hr, map_smul, smul_eq_mul] at he
  change (∑ x : G, LinearMap.trace k V (V.ρ g * (V.ρ x * P * V.ρ x⁻¹))) =
    (Fintype.card (supplierWeightStabilizer A χ) : k) * V.character g at he
  have he' : (Fintype.card (supplierWeightStabilizer A χ) : k) * V.character g =
      ∑ x : G, LinearMap.trace k V (V.ρ (x⁻¹ * g * x) * P) := by
    rw [← he]
    exact Finset.sum_congr rfl (fun x _ => ht x)
  rw [he']
  rw [← Equiv.sum_comp (Equiv.inv G)
    (fun x : G => LinearMap.trace k V (V.ρ (x⁻¹ * g * x) * P))]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [Equiv.inv_apply, inv_inv] using supplier_trace_weight_projection V A χ hn
    (x * g * x⁻¹)

/-- A simple representation has the character induced from its actual nonzero inertia
 weight representation, with the normalized induction convention.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §8.5. -/
theorem supplier_inertia_character {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Fintype G] (V : FDRep k G) [Simple V]
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) [Fintype (supplierWeightStabilizer A χ)] (g : G) :
    V.character g = papersIndCF (supplierWeightStabilizer A χ)
      (supplierInertiaFDRep V A χ).character g := by
  have hc : (Fintype.card (supplierWeightStabilizer A χ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  unfold papersIndCF
  rw [← supplier_inertia_character_sum V A χ hn g, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end HodgeLean.Foundations.Program.G34Native
