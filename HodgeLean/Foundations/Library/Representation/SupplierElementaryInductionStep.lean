module

public import HodgeLean.Foundations.Library.Representation.SupplierElementaryUnit
public import HodgeLean.Foundations.Library.Representation.SupplierElementaryPrimeWitness

@[expose] public section

/-! The integral elementary-subgroup generation step in Brauer induction. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- Every complex character is an integral sum of induced irreducible elementary characters.
Source: Serre, Linear Representations of Finite Groups, §10.3, Theorem 18;
Isaacs, Character Theory of Finite Groups, Chapter 8, Theorem 8.4. -/
theorem supplier_elementary_induction_aux
    {G : Type*} [Group G] [Fintype G] (σ : FDRep ℂ G) :
    ∃ (N : ℕ) (Hs : Fin N → Subgroup G)
      (τ : (b : Fin N) → FDRep ℂ (Hs b)) (n : Fin N → ℤ),
      (∀ b, ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup (Hs b),
        IsCyclic C ∧ IsPGroup p P ∧ Nat.Coprime (Nat.card C) p ∧
        Nonempty (C × P ≃* Hs b)) ∧
      (∀ b, Simple (τ b)) ∧
      ∀ g, σ.character g = ∑ b, (n b : ℂ) * papersIndCF (Hs b) (τ b).character g := by
  let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (Nat.card G)
  have hu : (1 : G → ℂ) ∈ supplierElementaryCharacterLattice ℂ G :=
    supplier_elementary_unit_of_prime_witness (G := G) ζ hζ
      (fun p hp => supplier_elementary_prime_witness_aux (G := G) ζ hζ p hp)
  have hσ : σ.character ∈ supplierElementaryCharacterLattice ℂ G :=
    supplier_induced_unit_generates _ hu σ.character (Submodule.subset_span ⟨σ, rfl⟩)
  exact supplier_induced_lattice_finite_terms _ σ.character hσ

end HodgeLean.Foundations.Program.G34Native
