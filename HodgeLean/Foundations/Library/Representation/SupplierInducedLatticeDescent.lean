module

public import HodgeLean.Foundations.Library.Representation.SupplierCoinducedCharacter
public import HodgeLean.Foundations.Library.Representation.SupplierInducedCharacterLattice
public import HodgeLean.Foundations.Library.Representation.SupplierVirtualCharacterDescent

/-! The actual induced integer lattice inside the virtual-character lattice. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] Fintype.ofFinite

/-- The induced integer lattice of any subgroup family lies in the actual ambient
 virtual-character lattice.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §10.3. -/
theorem supplier_induced_lattice_le_virtual {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (S : Set (Subgroup G)) :
    supplierInducedCharacterLattice k G S ≤
      (supplierVirtualCharacterRing k G).toAddSubgroup.toIntSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H, _, V, rfl⟩
  exact supplier_induced_character_mem_virtual H V

/-- Enlarged coefficients in an induced integer lattice descend to integers for an ambient
 virtual character when the coefficient ring retracts to the integers.
Source: Serre, Linear Representations of Finite Groups, §10.3, coefficient descent. -/
theorem supplier_induced_lattice_descent {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Fintype G] (S : Set (Subgroup G)) (A : Subring k)
    (t : A →ₗ[ℤ] ℤ) (ht : t 1 = 1) (f : G → k)
    (hf : f ∈ supplierVirtualCharacterRing k G)
    (hfA : f ∈ Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k))) :
    f ∈ supplierInducedCharacterLattice k G S := by
  exact supplier_virtual_character_integral_descent A t ht _
    (supplier_induced_lattice_le_virtual S) f hf hfA

/-- The enlarged-coefficient span of an induced integer lattice remains stable under
 products; no ambient arbitrary-function ideal assumption is used.
Source: Serre, Linear Representations of Finite Groups, §10.3, projection-formula argument. -/
theorem supplier_induced_scalar_span_mul {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (S : Set (Subgroup G)) (A : Subring k) (f g : G → k)
    (hf : f ∈ Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k)))
    (hg : g ∈ Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k))) :
    f * g ∈ Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k)) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    exact Submodule.subset_span
      (supplier_induced_lattice_mul S f g (supplier_induced_lattice_le_virtual S hf) hg)
  | zero_left g hg => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right f hf => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left f g h hf hg hh ihf ihg => rw [add_mul]; exact Submodule.add_mem _ ihf ihg
  | add_right f g h hf hg hh ihg ihh => rw [mul_add]; exact Submodule.add_mem _ ihg ihh
  | smul_left a f g hf hg ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih
  | smul_right a f g hf hg ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih

end HodgeLean.Foundations.Program.G34Native
