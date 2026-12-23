module

public import HodgeLean.Foundations.Parabolic.TupleCoordinates

@[expose] public section

/-! # Coordinate transport of the tuple form -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
variable {K : Type*} [Field K] [StarRing K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
variable {T U : Fin r → Matrix ι ι K} (P : (Matrix ι ι K)ˣ)
variable (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i)
include hP

lemma coord_F (a : Fin r → ι → K) (i : Fin r) :
    pc_F U (fun j => (P : Matrix ι ι K) *ᵥ a j) i = (P : Matrix ι ι K) *ᵥ pc_F T a i := by
  simp only [pc_F_unfold, coord_c _ hP, Matrix.mulVec_sum, Matrix.mulVec_mulVec, coord_Q _ hP]

lemma coord_product_one (hp : (List.ofFn T).prod = 1) : (List.ofFn U).prod = 1 := by
  have h := coord_prod (P : Matrix ι ι K) hP (List.finRange r)
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, hp, mul_one] at h
  have hh := congrArg (fun M : Matrix ι ι K => M * (↑P⁻¹ : Matrix ι ι K)) h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hh

omit hP in
lemma coord_form_expr (H J : Matrix ι ι K)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H) :
    J = (↑P⁻¹ : Matrix ι ι K)ᴴ * H * (↑P⁻¹ : Matrix ι ι K) := by
  rw [← hJ]
  rw [mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mul_assoc, ← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one, one_mul]

omit hP in
lemma coord_form_hermitian (H J : Matrix ι ι K) (hH : Hᴴ = H)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H) : Jᴴ = J := by
  rw [coord_form_expr P H J hJ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, mul_assoc]

lemma coord_form_invariant (H J : Matrix ι ι K)
    (hi : ∀ i, (T i)ᴴ * H * T i = H)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H) :
    ∀ i, (U i)ᴴ * J * U i = J := by
  intro i
  have hUi : U i = (P : Matrix ι ι K) * T i * (↑P⁻¹ : Matrix ι ι K) := by
    rw [← hP i, mul_assoc, Units.mul_inv, mul_one]
  rw [hUi, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = (↑P⁻¹ : Matrix ι ι K)ᴴ * (T i)ᴴ *
        ((P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K)) * T i * (↑P⁻¹ : Matrix ι ι K) := by
      simp only [mul_assoc]
    _ = (↑P⁻¹ : Matrix ι ι K)ᴴ * H * (↑P⁻¹ : Matrix ι ι K) := by
      rw [hJ]
      simpa only [mul_assoc] using congrArg
        (fun M => (↑P⁻¹ : Matrix ι ι K)ᴴ * M * (↑P⁻¹ : Matrix ι ι K)) (hi i)
    _ = J := (coord_form_expr P H J hJ).symm

lemma coord_invFree (H J : Matrix ι ι K)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H)
    (a b : Fin r → ι → K) :
    pc_SInvFree U J (fun i => (P : Matrix ι ι K) *ᵥ a i)
      (fun i => (P : Matrix ι ι K) *ᵥ b i) = pc_SInvFree T H a b := by
  have hq (i : Fin r) (v : ι → K) :
      pc_Q U i *ᵥ ((P : Matrix ι ι K) *ᵥ v) =
        (P : Matrix ι ι K) *ᵥ (pc_Q T i *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, coord_Q _ hP, ← Matrix.mulVec_mulVec]
  have fibre (x y : ι → K) :
      star ((P : Matrix ι ι K) *ᵥ x) ⬝ᵥ (J *ᵥ ((P : Matrix ι ι K) *ᵥ y)) =
        star x ⬝ᵥ (H *ᵥ y) := by
    calc
      _ = star x ⬝ᵥ (((P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K)) *ᵥ y) := by
        simp only [Matrix.star_mulVec, Matrix.mulVec_mulVec, dotProduct_mulVec,
          Matrix.vecMul_vecMul, mul_assoc]
      _ = _ := by rw [hJ]
  simp only [pc_SInvFree_unfold]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_F P hP, coord_c _ hP, hq, hq, ← Matrix.mulVec_add]
  exact fibre _ _

end HodgeLean.Foundations.Parabolic
