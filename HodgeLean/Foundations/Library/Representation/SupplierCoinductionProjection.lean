module

public import HodgeLean.Papers.PapersSupplyDefs
public import Mathlib.RepresentationTheory.Coinduced

/-! Averaging projection onto equivariant functions for finite subgroup coinduction. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Averaging the subgroup covariance equation projects all functions onto coinduced functions.
Source: Serre, Linear Representations of Finite Groups, §7.1–7.2, induced representation formula. -/
def supplierCoinductionProjection {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) [Fintype H] (V : FDRep k H) :
    (G → V) →ₗ[k] Representation.coindV H.subtype V.ρ where
  toFun f := ⟨fun x => (Fintype.card H : k)⁻¹ • ∑ h : H, V.ρ h⁻¹ (f ((h : G) * x)), by
    intro s x
    change (Fintype.card H : k)⁻¹ • ∑ h : H, V.ρ h⁻¹ (f ((h : G) * ((s : G) * x))) =
      V.ρ s ((Fintype.card H : k)⁻¹ • ∑ h : H, V.ρ h⁻¹ (f ((h : G) * x)))
    rw [map_smul, map_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight s)
    intro h
    change V.ρ h⁻¹ (f ((h : G) * ((s : G) * x))) =
      V.ρ s (V.ρ (h * s)⁻¹ (f (((h * s : H) : G) * x)))
    have he : V.ρ s * V.ρ (h * s)⁻¹ = V.ρ h⁻¹ := by
      rw [← map_mul]
      simp only [mul_inv_rev, mul_inv_cancel_left]
    rw [← Module.End.mul_apply, he, Subgroup.coe_mul, mul_assoc]⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply, ← Finset.smul_sum, smul_comm c]

/-- The averaging map fixes every equivariant function, retaining the subgroup-order factor.
Source: Serre, Linear Representations of Finite Groups, §7.1–7.2. -/
theorem supplier_coinductionProjection_fixed {k G : Type*} [Field k] [CharZero k] [Group G]
    (H : Subgroup G) [Fintype H] (V : FDRep k H)
    (f : Representation.coindV H.subtype V.ρ) :
    supplierCoinductionProjection H V (f : G → V) = f := by
  apply Subtype.ext
  funext x
  change (Fintype.card H : k)⁻¹ • ∑ h : H, V.ρ h⁻¹ (f.val ((h : G) * x)) = f.val x
  have he (h : H) : V.ρ h⁻¹ (f.val ((h : G) * x)) = f.val x := by
    have hf : f.val ((h : G) * x) = V.ρ h (f.val x) := f.property h x
    rw [hf]
    change (V.ρ h⁻¹ * V.ρ h) (f.val x) = f.val x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

end HodgeLean.Foundations.Program.G34Native
