module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimePartUniqueness

@[expose] public section

/-! Functorial transport of the prime factors in finite groups. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every group homomorphism transports both factors of the prime decomposition.
Source: Serre, Linear Representations of Finite Groups, §10.3, uniqueness of the factors. -/
theorem supplier_primeParts_map {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (f : G →* H) (p : ℕ) (hp : p.Prime) (x : G) :
    supplierPrimeFreePart p hp (f x) = f (supplierPrimeFreePart p hp x) ∧
      supplierPrimePowerPart p hp (f x) = f (supplierPrimePowerPart p hp x) := by
  have hc : Commute (f (supplierPrimeFreePart p hp x)) (f (supplierPrimePowerPart p hp x)) := by
    change f _ * f _ = f _ * f _
    rw [← map_mul, ← map_mul, (supplier_primeParts_factorization p hp x).2.eq]
  have hfree : (f (supplierPrimeFreePart p hp x)) ^ ordCompl[p] (orderOf x) = 1 := by
    rw [← map_pow, supplier_primeFreePart_annihilator, map_one]
  have hprime : ¬ p ∣ orderOf (f (supplierPrimeFreePart p hp x)) := by
    intro hdiv
    exact Nat.not_dvd_ordCompl hp (orderOf_pos x).ne'
      (hdiv.trans (orderOf_dvd_of_pow_eq_one hfree))
  have hpower : (f (supplierPrimePowerPart p hp x)) ^ p ^ (orderOf x).factorization p = 1 := by
    rw [← map_pow, supplier_primePowerPart_annihilator, map_one]
  have he := supplier_primeFreePart_of_commuting p hp hc hprime hpower
  rw [← map_mul, (supplier_primeParts_factorization p hp x).1] at he
  refine ⟨he, ?_⟩
  simp only [supplierPrimePowerPart, he, map_mul, map_inv]

/-- Conjugation transports both prime factors with the original conjugation convention.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_primeParts_conjugate {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (g x : G) :
    supplierPrimeFreePart p hp (g * x * g⁻¹) = g * supplierPrimeFreePart p hp x * g⁻¹ ∧
      supplierPrimePowerPart p hp (g * x * g⁻¹) = g * supplierPrimePowerPart p hp x * g⁻¹ := by
  exact supplier_primeParts_map (MulAut.conj g).toMonoidHom p hp x

end HodgeLean.Foundations.Program.G34Native
