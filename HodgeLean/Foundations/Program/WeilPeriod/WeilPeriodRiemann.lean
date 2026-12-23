module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraph

@[expose] public section

/-! Trace-form identities on balanced graph filtrations. -/
noncomputable section
open scoped TensorProduct Matrix ComplexOrder
namespace HodgeLean.Foundations.Program
variable {n : ℕ}

/-- Normalizing each real diagonal entry leaves only its sign in the complex trace form.
Source: van Geemen, LNM 1594, §§5.7–5.10 (real diagonal normalization). -/
theorem weil_period_pairing_normalized
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (s t : ℂ) (i j : Fin n ⊕ Fin n) :
    (weil_period_E d).baseChange ℂ (weil_period_eigen r s i) (weil_period_eigen r t j) =
      if i = j then Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i *
        ((t - s) / (Complex.I * (Real.sqrt 3 : ℂ))) else 0 := by
  rw [weil_period_pairing_eigen]
  split_ifs <;> simp only [hnorm]

/-- The transpose in the second graph block makes the whole graph isotropic.
Source: van Geemen, LNM 1594, §§5.7–5.10 (the Riemann bilinear relations). -/
theorem weil_period_pairing_frame
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (Z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n ⊕ Fin n) :
    (weil_period_E d).baseChange ℂ (weil_period_frame r Z i) (weil_period_frame r Z j) = 0 := by
  cases i <;> cases j <;>
    simp [weil_period_frame, map_add, map_sum, map_smul, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, weil_period_pairing_normalized d r hnorm,
      Finset.sum_mul, Finset.mul_sum] <;> ring

/-- The entire graph is isotropic for the integral trace form.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_pairing_F
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (Z : Matrix (Fin n) (Fin n) ℂ)
    (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) (hx : x ∈ weil_period_F r Z)
    (y : ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) (hy : y ∈ weil_period_F r Z) :
    (weil_period_E d).baseChange ℂ x y = 0 := by
  rw [weil_period_F] at hx hy
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  simp [weil_period_pairing_frame d r hnorm]

/-- The two Riemann Gram blocks are the bounded-domain matrices.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_riemann_frame_gram
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (Z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n ⊕ Fin n) :
    Complex.I * (weil_period_E d).baseChange ℂ (weil_period_frame r Z i)
      (b2_conj _ (weil_period_frame r Z j)) = (2 / (Real.sqrt 3 : ℂ)) *
        (match i, j with
        | Sum.inl a, Sum.inl b => (1 - Zᴴ * Z) b a
        | Sum.inr a, Sum.inr b => (1 - Z * Zᴴ) a b
        | _, _ => 0) := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by positivity
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      simp [weil_period_frame, b2a_conj_smul, weil_period_conj_eigen,
        map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, weil_period_pairing_normalized d r hnorm,
        Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [← mul_assoc, mul_neg, ← Finset.sum_mul, Finset.sum_neg_distrib]
      by_cases hab : a = b
      · subst b
        simp only [Matrix.one_apply_eq, ite_true]
        field_simp [hs, Complex.I_ne_zero]
        ring
      · simp only [hab, Ne.symm hab, Matrix.one_apply, hab, Ne.symm hab, ite_false]
        field_simp [hs, Complex.I_ne_zero]
        ring
    | inr b =>
      simp [weil_period_frame, b2a_conj_smul, weil_period_conj_eigen,
        map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, weil_period_pairing_normalized d r hnorm]
  | inr a =>
    cases j with
    | inl b =>
      simp [weil_period_frame, b2a_conj_smul, weil_period_conj_eigen,
        map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, weil_period_pairing_normalized d r hnorm]
    | inr b =>
      simp [weil_period_frame, b2a_conj_smul, weil_period_conj_eigen,
        map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, weil_period_pairing_normalized d r hnorm,
        Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hc : ∀ x, star (Z b x) * Z a x = Z a x * star (Z b x) := fun x => mul_comm _ _
      simp only [← mul_assoc, mul_neg, starRingEnd_apply, hc]
      simp only [← mul_assoc, mul_neg, ← Finset.sum_mul, Finset.sum_neg_distrib]
      by_cases hab : a = b
      · subst b
        simp only [Matrix.one_apply_eq, ite_true]
        field_simp [hs, Complex.I_ne_zero]
        ring
      · simp only [hab, Ne.symm hab, Matrix.one_apply, hab, Ne.symm hab, ite_false]
        field_simp [hs, Complex.I_ne_zero]
        ring

#print axioms weil_period_pairing_normalized
#print axioms weil_period_pairing_frame
#print axioms weil_period_pairing_F
#print axioms weil_period_riemann_frame_gram
end HodgeLean.Foundations.Program
