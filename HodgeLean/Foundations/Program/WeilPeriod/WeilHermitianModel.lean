module

public import HodgeLean.Foundations.HermitianForm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! Balanced rational Hermitian models with variable determinant class. -/

noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

/-- Diagonal coordinates with equal positive and negative blocks, scaling one negative entry.
Source: van Geemen, LNM 1594, §§5.2–5.4; Landherr, Abh. Math. Sem. Hamburg 11
(1936), 245–248 (dimension, signature and determinant invariants). -/
def weil_model_diagonal (m : ℕ) (q : ℚ) : Fin (m + 1) ⊕ Fin (m + 1) → ℚ :=
  Sum.elim (fun _ => 1) (fun j => -(if j = 0 then q else 1))

example (m : ℕ) (q : ℚ) : weil_model_diagonal m q (Sum.inr 0) = -q := by
  simp [weil_model_diagonal]

/-- Positive scaling preserves the balanced signature of the model.
Source: van Geemen, LNM 1594, §§5.2–5.4; Sylvester's law of inertia. -/
theorem weil_model_signature (m : ℕ) (q : ℚ) (hq : 0 < q) :
    hermSignature (diagForm (a := -3) (b := 0) (weil_model_diagonal m q)) =
      (m + 1, m + 1) := by
  rw [hermSignature_diagForm (by norm_num)]
  have hp : {i | 0 < weil_model_diagonal m q i} =
      Set.range (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1)) := by
    ext i
    cases i with
    | inl j => simp [weil_model_diagonal]
    | inr j =>
      by_cases hj : j = 0 <;> simp [weil_model_diagonal, hj, hq.le]
  have hn : {i | weil_model_diagonal m q i < 0} =
      Set.range (Sum.inr : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1)) := by
    ext i
    cases i with
    | inl j => simp [weil_model_diagonal]
    | inr j =>
      by_cases hj : j = 0 <;> simp [weil_model_diagonal, hj, hq]
  rw [hp, hn, Set.ncard_range_of_injective Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective]
  simp only [Nat.card_fin]

/-- Every model coefficient is nonzero under positive scaling.
Source: the diagonal model and nondegeneracy of a diagonal Hermitian form. -/
theorem weil_model_diagonal_ne (m : ℕ) (q : ℚ) (hq : 0 < q) :
    ∀ i, weil_model_diagonal m q i ≠ 0 := by
  intro i
  cases i with
  | inl j => simp [weil_model_diagonal]
  | inr j =>
    by_cases hj : j = 0 <;> simp [weil_model_diagonal, hj, hq.ne']

/-- The varying entry gives determinant `(-1)^(m+1) q` before passing to norm classes.
Source: the diagonal Gram determinant formula; van Geemen, LNM 1594, §5.4. -/
theorem weil_model_determinant (m : ℕ) (q : ℚ) :
    gramDetℚ (diagForm (a := -3) (b := 0) (weil_model_diagonal m q))
      (Pi.basisFun _ _) = (-1 : ℚ) ^ (m + 1) * q := by
  rw [gramDetℚ_diagForm, Fintype.prod_sum_type]
  simp only [weil_model_diagonal, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, one_mul]
  simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_ite_eq']

#print axioms weil_model_signature
#print axioms weil_model_diagonal_ne
#print axioms weil_model_determinant

end HodgeLean.Foundations.Program
