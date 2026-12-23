module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightProjection
public import HodgeLean.Foundations.Library.Representation.SupplierInertiaRepresentation

/-! Trace computations for the actual inertia weight representation. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
attribute [local instance] Classical.propDecidable

/-- Projecting a group action back onto a weight gives the inertia action on its stabilizer
 and zero away from that stabilizer.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §8.5. -/
theorem supplier_projected_weight_action {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (g : G) :
    (supplierWeightProjection V A χ hn).comp
      ((V.ρ g).comp (supplierWeightSpace V.ρ A χ).subtype) =
      if hg : g ∈ supplierWeightStabilizer A χ then
        (supplierInertiaFDRep V A χ).ρ ⟨g, hg⟩ else 0 := by
  classical
  by_cases hg : g ∈ supplierWeightStabilizer A χ
  · rw [dif_pos hg]
    apply LinearMap.ext
    intro w
    change supplierWeightProjection V A χ hn (V.ρ g w) =
      (supplierInertiaWeight V.ρ A χ).toRepresentation ⟨g, hg⟩ w
    exact supplier_weightProjection_self V A χ hn
      ((supplierInertiaWeight V.ρ A χ).toRepresentation ⟨g, hg⟩ w)
  · rw [dif_neg hg]
    apply LinearMap.ext
    intro w
    change supplierWeightProjection V A χ hn (V.ρ g w) = 0
    exact supplier_weightProjection_other V A χ hn (supplierConjugateWeight A χ g) hg
      (V.ρ g w) (supplier_weightSpace_conjugate V.ρ A χ g w w.property)

/-- The trace of an action followed by the weight projection is the inertia character,
 extended by zero outside its subgroup.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §8.5. -/
theorem supplier_trace_weight_projection {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) (g : G) :
    LinearMap.trace k V (V.ρ g * ((supplierWeightSpace V.ρ A χ).subtype.comp
      (supplierWeightProjection V A χ hn))) =
      if hg : g ∈ supplierWeightStabilizer A χ then
        (supplierInertiaFDRep V A χ).character ⟨g, hg⟩ else 0 := by
  change LinearMap.trace k V (((V.ρ g).comp (supplierWeightSpace V.ρ A χ).subtype).comp
    (supplierWeightProjection V A χ hn)) = _
  rw [LinearMap.trace_comp_comm', supplier_projected_weight_action V A χ hn g]
  split_ifs with hg
  · rfl
  · exact map_zero _

end HodgeLean.Foundations.Program.G34Native
