module

public import HodgeLean.Foundations.Library.Representation.SupplierCoinductionDiagonal
public import HodgeLean.Foundations.Library.Representation.SupplierTracePi

/-! Trace of coinduction through its averaging projection. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The trace on coinduced functions equals the trace of translation followed by averaging
 on the full function space.
Source: Serre, Linear Representations of Finite Groups, §7.2; Mathlib, trace_comp_comm'. -/
theorem supplier_coinduction_trace_projection {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (V : FDRep k H) (g : G) :
    LinearMap.trace k (Representation.coindV H.subtype V.ρ)
      (Representation.coind H.subtype V.ρ g) =
    LinearMap.trace k (G → V)
      ((Representation.coindV H.subtype V.ρ).subtype.comp
        ((supplierCoinductionProjection H V).comp (LinearMap.funLeft k V (· * g)))) := by
  let p := supplierCoinductionProjection H V
  let i := (Representation.coindV H.subtype V.ρ).subtype
  let T := LinearMap.funLeft k V (· * g)
  have he : (p.comp T).comp i = Representation.coind H.subtype V.ρ g := by
    apply LinearMap.ext
    intro f
    change supplierCoinductionProjection H V
      ((Representation.coind H.subtype V.ρ g f) : G → V) = _
    exact supplier_coinductionProjection_fixed H V _
  change LinearMap.trace k _ (Representation.coind H.subtype V.ρ g) =
    LinearMap.trace k _ (i.comp (p.comp T))
  rw [← he, LinearMap.trace_comp_comm']

/-- Each diagonal block of projected translation is the normalized subgroup action of the
 conjugate, or zero when that conjugate is outside the subgroup.
Source: Serre, Linear Representations of Finite Groups, §7.2. -/
theorem supplier_coinduction_projection_diagonal {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) [Fintype H] (V : FDRep k H) (g x : G) :
    (LinearMap.proj x).comp
      (((Representation.coindV H.subtype V.ρ).subtype.comp
        ((supplierCoinductionProjection H V).comp (LinearMap.funLeft k V (· * g)))).comp
          (LinearMap.single k (fun _ : G => V) x)) =
      if hz : x * g * x⁻¹ ∈ H then (Fintype.card H : k)⁻¹ • V.ρ ⟨_, hz⟩ else 0 := by
  apply LinearMap.ext
  intro v
  change (Fintype.card H : k)⁻¹ •
    (∑ h : H, V.ρ h⁻¹ ((Pi.single x v : G → V) ((h : G) * x * g))) = _
  rw [supplier_coinduction_diagonal_sum H V x g v]
  by_cases hz : x * g * x⁻¹ ∈ H
  · simp only [dif_pos hz, LinearMap.smul_apply]
  · simp only [dif_neg hz, smul_zero, LinearMap.zero_apply]

/-- Coinduction from a finite subgroup has the normalized induced class function as its
 character, with conjugation in the supplied order.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_coinduction_character {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (V : FDRep k H) (g : G) :
    (Representation.coind H.subtype V.ρ).character g = papersIndCF H V.character g := by
  rw [Representation.character, supplier_coinduction_trace_projection H V g,
    supplier_trace_pi (fun _ : G => V)]
  simp only [supplier_coinduction_projection_diagonal]
  unfold papersIndCF
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hz
  · rw [map_smul]
    rfl
  · rw [map_zero, mul_zero]

end HodgeLean.Foundations.Program.G34Native
