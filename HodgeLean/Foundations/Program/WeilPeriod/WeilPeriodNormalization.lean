module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodIntegralModel

@[expose] public section

/-! Real normalizations for the cleared integral Hermitian models. -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- The inverse square root of the absolute integral coefficient.
Source: van Geemen, LNM 1594, §§5.7–5.10 (normalization to signature coordinates). -/
def weil_period_normalization (m : ℕ) (q : ℚ)
    (i : Fin (m + 1) ⊕ Fin (m + 1)) : ℝ :=
  (Real.sqrt |(weil_period_diag m q i : ℝ)|)⁻¹

example (m : ℕ) (i : Fin (m + 1) ⊕ Fin (m + 1)) :
    weil_period_normalization m 1 i = 1 := by
  cases i <;> simp [weil_period_normalization, weil_period_diag]

/-- Every real normalization is nonzero for a positive rational model coefficient.
Source: positivity of the absolute value of each nonzero diagonal coefficient. -/
theorem weil_period_normalization_ne (m : ℕ) (q : ℚ) (hq : 0 < q) :
    ∀ i, weil_period_normalization m q i ≠ 0 := by
  intro i
  apply inv_ne_zero
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  apply abs_pos.mpr
  exact_mod_cast weil_period_diag_ne m q hq i

/-- The normalized trace form has coefficients exactly plus one and minus one.
Source: van Geemen, LNM 1594, §§5.7–5.10 (real signature coordinates). -/
theorem weil_period_normalization_sign (m : ℕ) (q : ℚ) (hq : 0 < q)
    (i : Fin (m + 1) ⊕ Fin (m + 1)) :
    (weil_period_normalization m q i : ℂ) ^ 2 * weil_period_diag m q i =
      Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i := by
  have hs := weil_period_diag_signs m q hq
  cases i with
  | inl j =>
    have hd : (0 : ℝ) < weil_period_diag m q (Sum.inl j) := by exact_mod_cast hs.1 j
    have hsq := Real.sq_sqrt hd.le
    have hn : Real.sqrt (weil_period_diag m q (Sum.inl j) : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hd)
    have heq : (Real.sqrt (weil_period_diag m q (Sum.inl j) : ℝ))⁻¹ ^ 2 *
        weil_period_diag m q (Sum.inl j) = 1 := by
      calc
        _ = (Real.sqrt (weil_period_diag m q (Sum.inl j) : ℝ))⁻¹ ^ 2 *
            (Real.sqrt (weil_period_diag m q (Sum.inl j) : ℝ)) ^ 2 :=
          congrArg (fun t : ℝ => (Real.sqrt (weil_period_diag m q (Sum.inl j) : ℝ))⁻¹ ^ 2 * t) hsq.symm
        _ = 1 := by field_simp
    simp only [weil_period_normalization, Sum.elim_inl, abs_of_pos hd]
    exact_mod_cast heq
  | inr j =>
    have hd : (weil_period_diag m q (Sum.inr j) : ℝ) < 0 := by exact_mod_cast hs.2 j
    have hsq := Real.sq_sqrt (neg_nonneg.mpr hd.le)
    have hn : Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hd))
    have heq : (Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ)))⁻¹ ^ 2 *
        weil_period_diag m q (Sum.inr j) = -1 := by
      have hval : (weil_period_diag m q (Sum.inr j) : ℝ) =
          -(Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ))) ^ 2 := by linarith
      calc
        _ = (Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ)))⁻¹ ^ 2 *
            (-(Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ))) ^ 2) :=
          congrArg (fun t : ℝ => (Real.sqrt (-(weil_period_diag m q (Sum.inr j) : ℝ)))⁻¹ ^ 2 * t) hval
        _ = -1 := by field_simp
    simp only [weil_period_normalization, Sum.elim_inr, abs_of_neg hd]
    exact_mod_cast heq

#print axioms weil_period_normalization_ne
#print axioms weil_period_normalization_sign
end HodgeLean.Foundations.Program
