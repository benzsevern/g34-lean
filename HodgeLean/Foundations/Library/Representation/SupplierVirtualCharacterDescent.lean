module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleCharacterIndependence
public import HodgeLean.Foundations.Library.Representation.SupplierIntegralRetraction

/-! Descending enlarged coefficients in the actual virtual-character lattice. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- An enlarged-coefficient expression for an actual virtual character descends to its
 integer sublattice whenever the coefficient subring retracts to the integers.
Source: Serre, Linear Representations of Finite Groups, §10.3, coefficient descent. -/
theorem supplier_virtual_character_integral_descent {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (A : Subring k) (t : A →ₗ[ℤ] ℤ) (ht : t 1 = 1)
    (L : Submodule ℤ (G → k))
    (hL : L ≤ (supplierVirtualCharacterRing k G).toAddSubgroup.toIntSubmodule)
    (f : G → k) (hf : f ∈ supplierVirtualCharacterRing k G)
    (hfA : f ∈ Submodule.span A (L : Set (G → k))) : f ∈ L := by
  let I := {f : G → k // ∃ V : FDRep k G, Simple V ∧ f = V.character}
  let b : I → (G → k) := fun f => f.val
  have hb : LinearIndependent A b := supplier_simple_characters_independent.restrict_scalars' A
  have hspan : Submodule.span ℤ (Set.range b) = supplierSimpleCharacterLattice k G := by
    apply congrArg (Submodule.span ℤ)
    exact Subtype.range_coe_subtype
  have hL' : L ≤ Submodule.span ℤ (Set.range b) := by
    rw [hspan, ← supplier_virtual_character_lattice_eq_simple]
    exact hL
  have hf' : f ∈ Submodule.span ℤ (Set.range b) := by
    rw [hspan, ← supplier_virtual_character_lattice_eq_simple]
    exact hf
  exact supplier_integral_span_descent hb t ht L hL' f hf' hfA

end HodgeLean.Foundations.Program.G34Native
