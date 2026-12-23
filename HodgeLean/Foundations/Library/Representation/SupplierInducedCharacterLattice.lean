module

public import HodgeLean.Foundations.Library.Representation.SupplierVirtualCharacterRing

/-! Integer spans of actual characters induced from a family of subgroups. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- The integer span of characters induced from the specified family of subgroups.
Source: Serre, Linear Representations of Finite Groups, §10.3, the image of induction. -/
def supplierInducedCharacterLattice (k G : Type*) [Field k] [Group G] [Fintype G]
    (S : Set (Subgroup G)) : Submodule ℤ (G → k) :=
  Submodule.span ℤ {f | ∃ H : Subgroup G, H ∈ S ∧
    ∃ V : FDRep k H, f = papersIndCF H V.character}

/-- Inducing any virtual character from a member of the subgroup family stays in its
 integer induced-character span.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_induced_virtual_mem {k G : Type*} [Field k] [Group G] [Fintype G]
    (S : Set (Subgroup G)) (H : Subgroup G) (hH : H ∈ S)
    (ψ : H → k) (hψ : ψ ∈ supplierVirtualCharacterRing k H) :
    papersIndCF H ψ ∈ supplierInducedCharacterLattice k G S := by
  let L := (supplierInductionLinear (k := k) H).restrictScalars ℤ
  have hle : Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := H))) ≤
      (supplierInducedCharacterLattice k G S).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨V, rfl⟩
    change papersIndCF H V.character ∈ supplierInducedCharacterLattice k G S
    exact Submodule.subset_span ⟨H, hH, V, rfl⟩
  exact hle hψ

/-- The integer induced-character span is stable under multiplication by virtual characters
 of the ambient group, through the normalized projection formula.
Source: Serre, Linear Representations of Finite Groups, §7.2 and §10.3. -/
theorem supplier_induced_lattice_mul {k G : Type*} [Field k] [Group G] [Fintype G]
    (S : Set (Subgroup G)) (f g : G → k) (hf : f ∈ supplierVirtualCharacterRing k G)
    (hg : g ∈ supplierInducedCharacterLattice k G S) :
    f * g ∈ supplierInducedCharacterLattice k G S := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨H, hH, V, rfl⟩ := hg
    have hp : papersIndCF H (fun h => f h * V.character h) = f * papersIndCF H V.character :=
      funext (supplier_induction_projection H f (supplier_virtual_character_conj f hf) V.character)
    rw [← hp]
    apply supplier_induced_virtual_mem S H hH
    exact (supplierVirtualCharacterRing k H).mul_mem
      (supplier_virtual_character_pullback H.subtype f hf) (Submodule.subset_span ⟨V, rfl⟩)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add g h hg hh ihg ihh => rw [mul_add]; exact Submodule.add_mem _ ihg ihh
  | smul r g hg ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih

/-- A unit induction identity generates every ambient virtual character inside the same
 integer induced-character lattice.
Source: Serre, Linear Representations of Finite Groups, §10.3, reduction to the unit. -/
theorem supplier_induced_unit_generates {k G : Type*} [Field k] [Group G] [Fintype G]
    (S : Set (Subgroup G)) (hone : (1 : G → k) ∈ supplierInducedCharacterLattice k G S)
    (f : G → k) (hf : f ∈ supplierVirtualCharacterRing k G) :
    f ∈ supplierInducedCharacterLattice k G S := by
  simpa only [mul_one] using supplier_induced_lattice_mul S f 1 hf hone

end HodgeLean.Foundations.Program.G34Native
