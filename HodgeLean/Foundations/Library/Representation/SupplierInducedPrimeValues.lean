module

public import HodgeLean.Foundations.Library.Representation.SupplierInducedLatticeDescent
public import HodgeLean.Foundations.Library.Representation.SupplierFiniteValueSpan
public import HodgeLean.Foundations.Library.Representation.SupplierBrauerPrimeCriterion

/-! Prime-local finite-valued witnesses inside actual induced character lattices. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Prime-local natural-valued witnesses in an enlarged coefficient span give an integer
 induction identity for the unit, after coefficient descent.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18. -/
theorem supplier_induced_unit_of_prime_values {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (S : Set (Subgroup G)) (A : Subring k)
    (t : A →ₗ[ℤ] ℤ) (ht : t 1 = 1)
    (h : ∀ p : ℕ, p.Prime → ∃ f : G → ℕ, (∀ g, ¬ p ∣ f g) ∧
      (fun g => (f g : k)) ∈
        Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k))) :
    (1 : G → k) ∈ supplierInducedCharacterLattice k G S := by
  apply supplier_brauer_prime_criterion (supplierInducedCharacterLattice k G S) (1 : G → k)
  intro p hp
  obtain ⟨f, hfp, hf⟩ := h p hp
  obtain ⟨m, hmp, hm⟩ := supplier_finite_values_in_span
    (Submodule.span A (supplierInducedCharacterLattice k G S : Set (G → k)))
    (fun x hx y hy => supplier_induced_scalar_span_mul S A x y hx hy) p hp f hf hfp
  have hvirt : (fun _ : G => (m : k)) ∈ supplierVirtualCharacterRing k G := by
    change (m : G → k) ∈ supplierVirtualCharacterRing k G
    exact natCast_mem (supplierVirtualCharacterRing k G) m
  have hmI := supplier_induced_lattice_descent S A t ht (fun _ : G => (m : k)) hvirt hm
  refine ⟨m, hmp, ?_⟩
  have he : (m : ℤ) • (1 : G → k) = (fun _ : G => (m : k)) := by
    funext g
    simp only [Pi.smul_apply, Pi.one_apply, zsmul_eq_mul, Int.cast_natCast, mul_one]
  rw [he]
  exact hmI

end HodgeLean.Foundations.Program.G34Native
