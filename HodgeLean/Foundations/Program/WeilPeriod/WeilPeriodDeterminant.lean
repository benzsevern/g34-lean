module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodIntegralModel

@[expose] public section

/-! Determinant class of the cleared integral balanced model. -/
noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

/-- Clearing denominators multiplies the Gram determinant by an even power.
Source: the diagonal determinant formula; van Geemen, LNM 1594, §5.4. -/
theorem weil_period_gram_determinant (m : ℕ) (q : ℚ) :
    gramDetℚ (diagForm (a := -3) (b := 0) (fun i => (weil_period_diag m q i : ℚ)))
      (Pi.basisFun _ _) =
        (q.den : ℚ) ^ (2 * (m + 1)) * ((-1 : ℚ) ^ (m + 1) * q) := by
  rw [gramDetℚ_diagForm]
  simp_rw [weil_period_diag_cast]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [← gramDetℚ_diagForm, weil_model_determinant]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Even-dimensional rational scaling does not change the Hermitian determinant norm class.
Source: van Geemen, LNM 1594, §5.4 (determinant modulo norms). -/
theorem weil_period_determinant_class (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ)) :
    detClass
      (diagForm (a := -3) (b := 0) (fun i => (weil_period_diag m q i : ℚ)))
      (diagForm_isSymm _)
      (diagForm_nondegenerate (fun i => by exact_mod_cast weil_period_diag_ne m q hq i)) =
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) := by
  let hd : ∀ i, (weil_period_diag m q i : ℚ) ≠ 0 :=
    fun i => by exact_mod_cast weil_period_diag_ne m q hq i
  rw [detClass_diagForm hd]
  let a : ℚˣ := Units.mk0 ((q : ℚ).den : ℚ) (by exact_mod_cast (q : ℚ).den_nz)
  let b : ℚˣ := (-1 : ℚˣ) ^ (m + 1) * q
  have hu : Units.mk0 (∏ i, (weil_period_diag m q i : ℚ))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)) = (a ^ (m + 1)) ^ 2 * b := by
    apply Units.ext
    change (∏ i, (weil_period_diag m q i : ℚ)) =
      (((q : ℚ).den : ℚ) ^ (m + 1)) ^ 2 * ((-1 : ℚ) ^ (m + 1) * (q : ℚ))
    rw [← gramDetℚ_diagForm, weil_period_gram_determinant]
    rw [← pow_mul]
    congr 2
    omega
  rw [hu]
  have ha : (((a ^ (m + 1)) ^ 2 : ℚˣ) :
      ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (sq_mem_normSubgroup (a ^ (m + 1)))
  change (((a ^ (m + 1)) ^ 2 : ℚˣ) :
      ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) * (b :
      ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) = _
  rw [ha, one_mul]

#print axioms weil_period_gram_determinant
#print axioms weil_period_determinant_class
end HodgeLean.Foundations.Program
