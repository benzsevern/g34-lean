module

public import HodgeLean.Papers.PapersSupplyDefs

/-! The integer-lattice criterion in prime-local induction. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Membership in an integer lattice follows from multiples prime to each prime.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18
(the ideal of integer multiples); principal ideals of the integers. -/
theorem supplier_brauer_prime_criterion {V : Type*} [AddCommGroup V]
    (M : Submodule ℤ V) (v : V)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ (m : ℤ) • v ∈ M) : v ∈ M := by
  let J : Ideal ℤ := M.comap (LinearMap.toSpanSingleton ℤ V v)
  let a : ℤ := Submodule.IsPrincipal.generator J
  have hu : IsUnit a := by
    by_contra hnu
    have hna : a.natAbs ≠ 1 := by
      simpa only [Int.isUnit_iff_natAbs_eq] using hnu
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hna
    obtain ⟨m, hpm, hm⟩ := h p hp
    have hmJ : (m : ℤ) ∈ J := hm
    have hadvd : a ∣ (m : ℤ) := by
      apply Ideal.mem_span_singleton.mp
      rw [Ideal.span_singleton_generator]
      exact hmJ
    exact hpm (hpa.trans (Int.dvd_natCast.mp hadvd))
  have ht : J = ⊤ := J.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem J) hu
  have hone : (1 : ℤ) ∈ J := ht ▸ Submodule.mem_top
  change (1 : ℤ) • v ∈ M at hone
  simpa only [one_smul] using hone

end HodgeLean.Foundations.Program.G34Native
