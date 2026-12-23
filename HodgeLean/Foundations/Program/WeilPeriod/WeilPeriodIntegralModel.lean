module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilHermitianModel
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodLattice

@[expose] public section

/-! Clearing denominators in balanced rational Hermitian models. -/
noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

/-- An integral diagonal obtained by clearing the denominator of the varying coefficient.
Source: van Geemen, LNM 1594, §5.10 (choice of an integral lattice). -/
def weil_period_diag (m : ℕ) (q : ℚ) : Fin (m + 1) ⊕ Fin (m + 1) → ℤ :=
  Sum.elim (fun _ => q.den) (fun j => -(if j = 0 then q.num else q.den))

example (m : ℕ) (q : ℚ) : weil_period_diag m q (Sum.inr 0) = -q.num := by
  simp [weil_period_diag]

/-- Clearing denominators scales the rational model by the positive integer denominator.
Source: van Geemen, LNM 1594, §5.10. -/
theorem weil_period_diag_cast (m : ℕ) (q : ℚ) (i : Fin (m + 1) ⊕ Fin (m + 1)) :
    (weil_period_diag m q i : ℚ) = (q.den : ℚ) * weil_model_diagonal m q i := by
  cases i with
  | inl j => simp [weil_period_diag, weil_model_diagonal]
  | inr j =>
    by_cases hj : j = 0
    · simp only [weil_period_diag, Sum.elim_inr, hj, ite_true, Int.cast_neg,
        weil_model_diagonal]
      have h := q.num_div_den
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      rw [div_eq_iff hd] at h
      linear_combination -h
    · simp [weil_period_diag, weil_model_diagonal, hj]

/-- The positive and negative blocks have the prescribed signs after clearing denominators.
Source: van Geemen, LNM 1594, §§5.4, 5.10. -/
theorem weil_period_diag_signs (m : ℕ) (q : ℚ) (hq : 0 < q) :
    (∀ i, 0 < weil_period_diag m q (Sum.inl i)) ∧
      (∀ i, weil_period_diag m q (Sum.inr i) < 0) := by
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  constructor
  · intro i; exact hd
  · intro i
    by_cases hi : i = 0 <;> simp [weil_period_diag, hi, hd, hn, q.den_pos]

/-- Every cleared diagonal coefficient is nonzero.
Source: the sign of the balanced diagonal coefficients. -/
theorem weil_period_diag_ne (m : ℕ) (q : ℚ) (hq : 0 < q) :
    ∀ i, weil_period_diag m q i ≠ 0 := by
  intro i
  cases i with
  | inl j => exact ne_of_gt ((weil_period_diag_signs m q hq).1 j)
  | inr j => exact ne_of_lt ((weil_period_diag_signs m q hq).2 j)

/-- The integral diagonal gives the same balanced Hermitian signature.
Source: Sylvester's law of inertia; van Geemen, LNM 1594, §5.4. -/
theorem weil_period_integral_signature (m : ℕ) (q : ℚ) (hq : 0 < q) :
    hermSignature (diagForm (a := -3) (b := 0) (fun i => (weil_period_diag m q i : ℚ))) =
      (m + 1, m + 1) := by
  rw [hermSignature_diagForm (by norm_num)]
  have hs := weil_period_diag_signs m q hq
  have hp : {i | (0 : ℚ) < weil_period_diag m q i} =
      Set.range (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1)) := by
    ext i
    cases i with
    | inl j => simp only [Set.mem_setOf_eq, Set.mem_range, Sum.inl.injEq, exists_eq,
        iff_true]; exact_mod_cast hs.1 j
    | inr j => simp only [Set.mem_setOf_eq, Set.mem_range, Sum.inl_ne_inr,
        exists_false, iff_false]; exact not_lt.mpr (by exact_mod_cast (hs.2 j).le)
  have hn : {i | (weil_period_diag m q i : ℚ) < 0} =
      Set.range (Sum.inr : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1)) := by
    ext i
    cases i with
    | inl j => simp only [Set.mem_setOf_eq, Set.mem_range, Sum.inr_ne_inl,
        exists_false, iff_false]; exact not_lt.mpr (by exact_mod_cast (hs.1 j).le)
    | inr j => simp only [Set.mem_setOf_eq, Set.mem_range, Sum.inr.injEq, exists_eq,
        iff_true]; exact_mod_cast hs.2 j
  rw [hp, hn, Set.ncard_range_of_injective Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective]
  simp only [Nat.card_fin]

#print axioms weil_period_diag_cast
#print axioms weil_period_diag_signs
#print axioms weil_period_diag_ne
#print axioms weil_period_integral_signature
end HodgeLean.Foundations.Program
