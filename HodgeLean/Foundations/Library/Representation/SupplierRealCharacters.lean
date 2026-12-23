module

public import HodgeLean.Papers.PapersSupply

/-! Supplier character identities in the integral lattice, retaining its torsion part. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers

variable {k G ι κ : Type*} [Field k] [CharZero k] [Group G]

/-- Inverting a supplier negates its character in the integral/mod-two lattice.
Source: G34 v1.5, §4.2, last paragraph; TT v0.16, Lemma 3.5. -/
theorem supplier_inverse_character
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G)
    (hbar : ∀ i g, (τbar i).character g = (τ i).character g⁻¹)
    (hη : ∀ j g, (η j).character g⁻¹ = (η j).character g)
    (H : Subgroup G) [Fintype H] (χ : H →* kˣ) :
    papersA τ τbar η H χ⁻¹ = -papersA τ τbar η H χ := by
  obtain ⟨hf, ht⟩ := papers_tt_conj τ τbar η hbar hη H χ
  apply Prod.ext
  · exact hf
  · rw [ht]
    funext j
    change (papersMult H (η j) χ : ZMod 2) = -(papersMult H (η j) χ : ZMod 2)
    exact (CharTwo.neg_eq _).symm

/-- Real linear characters contribute zero on both the integer and mod-two coordinates.
Source: G34 v1.5, Theorem 5.1, paragraph “Terms that vanish”. -/
theorem supplier_real_terms_zero
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G)
    (hbar : ∀ i g, (τbar i).character g = (τ i).character g⁻¹)
    (hforms : ∀ j, ∃ β : LinearMap.BilinForm k (η j),
      β.IsAlt ∧ β.Nondegenerate ∧
      ∀ g x y, β ((η j).ρ g x) ((η j).ρ g y) = β x y)
    (H : Subgroup G) [Fintype H] (χ : H →* kˣ) (hχ : χ ^ 2 = 1) :
    papersA τ τbar η H χ = 0 :=
  papers_g34_order_two_vanish τ τbar η hbar hforms H χ hχ

#print axioms supplier_inverse_character
#print axioms supplier_real_terms_zero

end HodgeLean.Foundations.Program.G34Native
