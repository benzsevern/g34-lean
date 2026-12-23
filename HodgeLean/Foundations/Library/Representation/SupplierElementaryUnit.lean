module

public import HodgeLean.Foundations.Library.Representation.SupplierElementaryCharacterLattice
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Integral elementary generation from prime-local cyclotomic witnesses. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Prime-local witnesses over the cyclotomic integer ring give the elementary unit identity.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18. -/
theorem supplier_elementary_unit_of_prime_witness {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (h : ∀ p : ℕ, p.Prime → ∃ f : G → ℕ, (∀ g, ¬ p ∣ f g) ∧
      (fun g => (f g : k)) ∈ Submodule.span (Algebra.adjoin ℤ ({ζ} : Set k)).toSubring
        (supplierElementaryCharacterLattice k G : Set (G → k))) :
    (1 : G → k) ∈ supplierElementaryCharacterLattice k G := by
  obtain ⟨t, ht⟩ := supplier_integral_adjoin_retraction ζ (hζ.isIntegral Nat.card_pos)
  let A := (Algebra.adjoin ℤ ({ζ} : Set k)).toSubring
  let tA : A →ₗ[ℤ] ℤ := t.toAddMonoidHom.toIntLinearMap
  have htA : tA 1 = 1 := ht
  exact supplier_induced_unit_of_prime_values _ A tA htA h

end HodgeLean.Foundations.Program.G34Native
