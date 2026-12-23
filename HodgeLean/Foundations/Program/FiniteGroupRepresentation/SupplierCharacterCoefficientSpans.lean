module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInducedCharacterLattice

@[expose] public section

/-! Pullback and induction in coefficient spans of actual virtual characters. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- Pullback along a monoid homomorphism preserves enlarged coefficient spans of actual
 virtual characters.
Source: Serre, Linear Representations of Finite Groups, §9.1 and §10.3. -/
theorem supplier_virtual_coefficient_pullback {k G H : Type*} [Field k] [Monoid G] [Monoid H]
    (A : Subring k) (q : H →* G) (ψ : G → k)
    (hψ : ψ ∈ Submodule.span A (supplierVirtualCharacterRing k G : Set (G → k))) :
    (fun h => ψ (q h)) ∈ Submodule.span A (supplierVirtualCharacterRing k H : Set (H → k)) := by
  let L : (G → k) →ₗ[A] (H → k) :=
    { toFun := fun f h => f (q h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span A (supplierVirtualCharacterRing k G : Set (G → k)) ≤
      (Submodule.span A (supplierVirtualCharacterRing k H : Set (H → k))).comap L := by
    apply Submodule.span_le.mpr
    intro f hf
    exact Submodule.subset_span (supplier_virtual_character_pullback q f hf)
  exact hle hψ

/-- Induction carries a coefficient span of subgroup virtual characters into the same
 coefficient span of the induced integer lattice.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_induced_coefficient_span_mem {k G : Type*} [Field k] [Group G] [Fintype G]
    (S : Set (Subgroup G)) (A : Subring k) (H : Subgroup G) (hH : H ∈ S) (ψ : H → k)
    (hψ : ψ ∈ Submodule.span A (supplierVirtualCharacterRing k H : Set (H → k))) :
    papersIndCF H ψ ∈ Submodule.span A
      (supplierInducedCharacterLattice k G S : Set (G → k)) := by
  let L := (supplierInductionLinear (k := k) H).restrictScalars A
  have hle : Submodule.span A (supplierVirtualCharacterRing k H : Set (H → k)) ≤
      (Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k))).comap L := by
    apply Submodule.span_le.mpr
    intro f hf
    exact Submodule.subset_span (supplier_induced_virtual_mem S H hH f hf)
  exact hle hψ

end HodgeLean.Foundations.Program.G34Native
