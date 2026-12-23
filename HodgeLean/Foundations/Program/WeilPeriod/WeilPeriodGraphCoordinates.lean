module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraph

@[expose] public section

/-! Recovering the retained matrix from its normalized balanced graph. -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ}

/-- The trailing negative spectral coordinates retain the entries of the graph matrix.
Source: van Geemen, LNM 1594, §§5.7–5.10 (graph coordinates). -/
theorem weil_period_spectral_frame_trailing (r : Fin n ⊕ Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (i : Fin n ⊕ Fin n) :
    weil_period_spectral (-1) (Sum.inr j) (weil_period_frame r Z i) =
      Sum.elim (fun k => 2 * (r (Sum.inr j) : ℂ) * Z j k) (fun _ => 0) i := by
  cases i <;> simp [weil_period_frame, map_sum, weil_period_spectral_eigen]
  ring

/-- The graph filtration determines its original matrix with no change of marking.
Source: uniqueness of graph coordinates, van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_F_injective (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0) :
    Function.Injective (weil_period_F r) := by
  intro Z W hZW
  apply Matrix.ext
  intro j i
  have hmem : weil_period_frame r Z (Sum.inl i) ∈ weil_period_F r W := by
    rw [← hZW]
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hcoeff : ∀ k, g (Sum.inl k) = if k = i then 1 else 0 := by
    intro k
    have hn : 2 * (r (Sum.inl k) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast hr _)
    have h := congrArg (weil_period_spectral (-1) (Sum.inl k)) hg
    simp only [map_sum, map_smul, weil_period_spectral_frame_left, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    by_cases hk : k = i
    · subst k
      simp only [ite_true, eq_self_iff_true] at h ⊢
      apply mul_right_cancel₀ hn
      simpa only [one_mul] using h
    · simp only [Sum.inl.injEq, Ne.symm hk, ite_false] at h
      simp only [hk, ite_false]
      exact (mul_eq_zero.mp h).resolve_right hn
  have ht := congrArg (weil_period_spectral (-1) (Sum.inr j)) hg
  simp only [map_sum, map_smul, weil_period_spectral_frame_trailing, smul_eq_mul] at ht
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, hcoeff, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
  apply mul_left_cancel₀ (show 2 * (r (Sum.inr j) : ℂ) ≠ 0 from
    mul_ne_zero (by norm_num) (by exact_mod_cast hr _))
  exact ht.symm

#print axioms weil_period_spectral_frame_trailing
#print axioms weil_period_F_injective
end HodgeLean.Foundations.Program
