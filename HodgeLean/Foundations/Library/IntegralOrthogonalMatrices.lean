module

public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! # Finiteness of integral matrices preserving a positive definite form

Each column of an integral isometry has prescribed form norm. Positive definiteness
makes each of these sets of columns finite.
-/

namespace Matrix

variable {n : Type*} [Fintype n]

/-- Preservation of a bilinear form extends from generators to their monoid. -/
theorem transpose_mul_mul_eq_of_mem_closure [DecidableEq n]
    (A : Matrix n n ℤ) (S : Set (Matrix n n ℤ))
    (hS : ∀ M ∈ S, M.transpose * A * M = A)
    {M : Matrix n n ℤ} (hM : M ∈ Submonoid.closure S) :
    M.transpose * A * M = A := by
  let T : Submonoid (Matrix n n ℤ) :=
    { carrier := {M | M.transpose * A * M = A}
      one_mem' := by simp only [Set.mem_setOf_eq, transpose_one, one_mul, mul_one]
      mul_mem' := by
        intro M N hM hN
        change M.transpose * A * M = A at hM
        change N.transpose * A * N = A at hN
        change (M * N).transpose * A * (M * N) = A
        rw [transpose_mul]
        calc
          N.transpose * M.transpose * A * (M * N) =
              N.transpose * (M.transpose * A * M) * N := by
                simp only [mul_assoc]
          _ = A := by rw [hM, hN] }
  exact (Submonoid.closure_le.mpr hS : Submonoid.closure S ≤ T) hM

/-- Integral matrices with bounded form norm in each column form a finite set. -/
theorem finite_setOf_column_norm_le {A : Matrix n n ℤ} (hA : A.PosDef) (r : n → ℤ) :
    {M : Matrix n n ℤ | ∀ j, (fun i => M i j) ⬝ᵥ A *ᵥ (fun i => M i j) ≤ r j}.Finite := by
  classical
  have hcols := Set.Finite.pi fun j => hA.finite_setOfPred_dotProduct_mulVec_le (r j)
  refine (hcols.image Matrix.transpose).subset ?_
  intro M hM
  refine ⟨M.transpose, ?_, Matrix.transpose_transpose M⟩
  intro j _
  exact hM j

/-- The integral matrices preserving a fixed positive definite integral form are finite. -/
theorem finite_setOf_transpose_mul_mul_eq {A : Matrix n n ℤ} (hA : A.PosDef) :
    {M : Matrix n n ℤ | M.transpose * A * M = A}.Finite := by
  refine (finite_setOf_column_norm_le hA (fun j => A j j)).subset ?_
  intro M hM j
  have hj := congrArg (fun B : Matrix n n ℤ => B j j) hM
  have hnorm : (fun i => M i j) ⬝ᵥ A *ᵥ (fun i => M i j) = A j j := by
    rw [← hj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact hnorm.le

/-- Any set of integral isometries of a positive definite form is finite. -/
theorem finite_of_preserves_posDef {A : Matrix n n ℤ} (hA : A.PosDef)
    {S : Set (Matrix n n ℤ)} (hS : ∀ M ∈ S, M.transpose * A * M = A) : S.Finite :=
  (finite_setOf_transpose_mul_mul_eq hA).subset hS

/-- Integral generators preserving a positive definite form generate a finite monoid. -/
theorem finite_closure_of_preserves_posDef [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.PosDef) (S : Set (Matrix n n ℤ))
    (hS : ∀ M ∈ S, M.transpose * A * M = A) :
    (Submonoid.closure S : Set (Matrix n n ℤ)).Finite :=
  finite_of_preserves_posDef hA fun _ hM =>
    transpose_mul_mul_eq_of_mem_closure A S hS hM

example : {M : Matrix (Fin 1) (Fin 1) ℤ | M.transpose * M = 1}.Finite := by
  have hpos : (1 : Matrix (Fin 1) (Fin 1) ℤ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one ?_
    intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      exact h
    simpa [dotProduct, Matrix.mulVec] using (mul_self_pos.mpr hx0)
  simpa only [Matrix.mul_one] using (finite_setOf_transpose_mul_mul_eq hpos)

end Matrix
