module

public import HodgeLean.Foundations.Library.Representation.SupplierBrauerFiniteValues

/-! The finite-value polynomial in multiplicatively stable additive lattices. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Subtracting the constant term of the finite-value polynomial leaves an element of any
 multiplicatively stable submodule containing the function.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18. -/
theorem supplier_finite_value_polynomial_mem {R T : Type*} [Ring R] [CommRing T] [Module R T]
    (M : Submodule R T) (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M)
    (F : T) (hF : F ∈ M) (s : Finset ℕ) :
    (∏ n ∈ s, ((n : T) - F)) - ((s.prod id : ℕ) : T) ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.cast_one, sub_self]
    exact M.zero_mem
  | @insert n s hn ih =>
    have hm := M.sub_mem (M.sub_mem (M.nsmul_mem ih n)
      (hmul F hF _ ih)) (M.nsmul_mem hF (s.prod id))
    have he : ((n : T) - F) * (∏ a ∈ s, ((a : T) - F)) - ((n * s.prod id : ℕ) : T) =
        n • ((∏ a ∈ s, ((a : T) - F)) - ((s.prod id : ℕ) : T)) -
          F * ((∏ a ∈ s, ((a : T) - F)) - ((s.prod id : ℕ) : T)) - (s.prod id) • F := by
      simp only [nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    change ((n : T) - F) * (∏ a ∈ s, ((a : T) - F)) - ((n * s.prod id : ℕ) : T) ∈ M
    rw [he]
    exact hm

/-- A natural-valued function in a multiplicatively stable submodule yields a constant
 prime to p when each of its values is prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3, proof of Theorem 18. -/
theorem supplier_finite_values_in_span {R k X : Type*} [Ring R] [CommRing k] [Fintype X]
    [Module R (X → k)] (M : Submodule R (X → k))
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) (p : ℕ) (hp : p.Prime) (f : X → ℕ)
    (hf : (fun x => (f x : k)) ∈ M) (hfp : ∀ x, ¬ p ∣ f x) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (fun _ : X => (m : k)) ∈ M := by
  classical
  let values := Finset.univ.image f
  let m := values.prod id
  have hmp : ¬ p ∣ m := by
    apply Prime.not_dvd_finsetProd (M := ℕ) (Nat.prime_iff.mp hp)
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hfp x
  have hprod : (∏ a ∈ values, ((a : X → k) - fun x => (f x : k))) = 0 := by
    funext x
    simp only [Finset.prod_apply, Pi.sub_apply, Pi.natCast_apply, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    exact sub_self _
  have hm := supplier_finite_value_polynomial_mem M hmul (fun x => (f x : k)) hf values
  rw [hprod, zero_sub] at hm
  refine ⟨m, hmp, ?_⟩
  change (m : X → k) ∈ M
  exact M.neg_mem_iff.mp hm

end HodgeLean.Foundations.Program.G34Native
