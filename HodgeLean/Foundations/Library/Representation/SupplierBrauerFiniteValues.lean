module

public import HodgeLean.Papers.PapersSupplyDefs

/-! The finite-value polynomial step in the prime-local induction argument. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The finite-value polynomial works inside any ring faithfully represented by functions.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18
(the polynomial over the set of values). -/
theorem supplier_brauer_finite_values_in_ring {R k X : Type*}
    [CommRing R] [CommRing k] [Fintype X]
    (e : R →+* (X → k)) (he : Function.Injective e)
    (I : Ideal R) (p : ℕ) (hp : p.Prime) (F : R) (f : X → ℕ)
    (hvalues : ∀ x, e F x = (f x : k)) (hf : F ∈ I) (hfp : ∀ x, ¬ p ∣ f x) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (m : R) ∈ I := by
  classical
  let values := Finset.univ.image f
  let m := values.prod id
  have hmp : ¬ p ∣ m := by
    apply Prime.not_dvd_finsetProd (M := ℕ) (Nat.prime_iff.mp hp)
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hfp x
  let q := Ideal.Quotient.mk I
  have hqf : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hprod : (∏ a ∈ values, ((a : R) - F)) = 0 := by
    apply he
    rw [map_prod, map_zero]
    funext x
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    simp only [map_sub, map_natCast, Pi.sub_apply, Pi.natCast_apply, hvalues, sub_self]
  have hqm : q (m : R) = 0 := by
    calc
      q (m : R) = ∏ a ∈ values, q ((a : R) - F) := by
        simp only [map_sub, hqf, sub_zero, map_natCast]
        exact Nat.cast_prod id values
      _ = q (∏ a ∈ values, ((a : R) - F)) := by rw [map_prod]
      _ = 0 := by rw [hprod, map_zero]
  exact ⟨m, hmp, Ideal.Quotient.eq_zero_iff_mem.mp hqm⟩

/-- A natural-valued function in an ideal yields a constant in the ideal, prime to p,
when each of its finitely many values is prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18
(the polynomial over the set of values). -/
theorem supplier_brauer_finite_values {k X : Type*} [CommRing k] [Fintype X]
    (I : Ideal (X → k)) (p : ℕ) (hp : p.Prime) (f : X → ℕ)
    (hf : (fun x => (f x : k)) ∈ I) (hfp : ∀ x, ¬ p ∣ f x) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (fun _ : X => (m : k)) ∈ I := by
  exact supplier_brauer_finite_values_in_ring (RingHom.id (X → k)) Function.injective_id
    I p hp (fun x => (f x : k)) f (fun _ => rfl) hf hfp

end HodgeLean.Foundations.Program.G34Native
