module

public import HodgeLean.Foundations.Library.Representation.SupplierIntegralBrauer

@[expose] public section

/-! The selected irreducible gives a basis vector with zero torsion coordinates. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {k G ι κ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [Fintype G]

omit [CharZero k] [Fintype G] in
/-- Schur orthogonality gives the selected basis vector in the full lattice.
The quaternionic exclusion is explicit rather than discarding those coordinates.
Source: G34 v1.5, Theorem 5.1, proof, “A homomorphism”; Serre, §2.3, Theorem 3. -/
theorem supplier_sigma_coordinate [DecidableEq ι]
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G) (σ : FDRep k G) (i₀ : ι)
    (hσ : Simple σ) (hτ : ∀ i, Simple (τ i)) (hτbar : ∀ i, Simple (τbar i))
    (hη : ∀ j, Simple (η j))
    (hστ : ∀ i, Nonempty (τ i ≅ σ) ↔ i = i₀)
    (hστbar : ∀ i, IsEmpty (τbar i ≅ σ)) (hση : ∀ j, IsEmpty (η j ≅ σ)) :
    supplierIntegralCharacter τ τbar η σ = (Pi.single i₀ 1, 0) := by
  let := hσ
  apply Prod.ext
  · funext i
    let := hτ i
    let := hτbar i
    simp only [supplierIntegralCharacter, FDRep.finrank_hom_simple_simple]
    have hn : ¬ Nonempty (τbar i ≅ σ) := fun ⟨e⟩ => (hστbar i).false e
    simp [hστ i, hn, Pi.single_apply, eq_comm]
  · funext j
    let := hη j
    simp only [supplierIntegralCharacter, FDRep.finrank_hom_simple_simple]
    simp [hση j]

omit [CharZero k] [IsAlgClosed k] [Fintype G] in
/-- Every linear character of a finite subgroup has positive finite order dividing its size.
Source: Serre, Linear Representations of Finite Groups, §1.1 (Lagrange's theorem). -/
theorem supplier_character_order (H : Subgroup G) [Fintype H] (χ : H →* kˣ) :
    0 < orderOf χ ∧ orderOf χ ∣ Fintype.card H := by
  have hp : χ ^ Fintype.card H = 1 := by
    ext h
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one,
      map_one]
  exact ⟨orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hp⟩),
    orderOf_dvd_of_pow_eq_one hp⟩

#print axioms supplier_sigma_coordinate
#print axioms supplier_character_order

end HodgeLean.Foundations.Program.G34Native
