module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFiniteDiagonalLog

@[expose] public section

/-! # Finite base change of square-zero local transport

The operators here are linear transport operators. Identifying them with
transport of a geometric smoothing is a separate comparison.
-/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [Module.Finite K E]

local instance : Module ℚ (Module.End K E) :=
  Module.compHom _ ((algebraMap K (Module.End K E)).comp (algebraMap ℚ K))

/-- A square-zero infinitesimal transport has exponential `1 + N`.
Source: Schmid, Invent. Math. 22 (1973), §4, exponential of nilpotent monodromy. -/
theorem boundary_exp_squareZero (N : Module.End K E) (hN : N * N = 0) :
    e1_expNil N = 1 + N := by
  have hpow : N ^ 2 = 0 := by simpa only [pow_two] using hN
  rw [e1_la1_expNil_eq_exp ⟨2, hpow⟩, IsNilpotent.exp_eq_sum hpow]
  simp [Finset.sum_range_succ]

/-- The finite logarithm of square-zero unipotent transport has no higher terms.
Source: Schmid, Invent. Math. 22 (1973), §4, finite logarithm. -/
theorem boundary_log_squareZero (N : Module.End K E) (hN : N * N = 0) :
    e1_logUnipotent (1 + N) = N := by
  rw [← boundary_exp_squareZero N hN]
  exact boundary_log_exp ⟨2, by simpa only [pow_two] using hN⟩

/-- A degree `c` base change multiplies a square-zero monodromy logarithm by `c`.
Source: G34 v1.5, Lemma 8.2; Schmid, Invent. Math. 22 (1973), §4. -/
theorem boundary_log_squareZero_power (N : Module.End K E) (hN : N * N = 0)
    (c : ℕ) : e1_logUnipotent ((1 + N) ^ c) = c • N := by
  have hu : IsNilpotent ((1 + N) - 1) := by
    simpa only [add_sub_cancel_left] using
      (show IsNilpotent N from ⟨2, by simpa only [pow_two] using hN⟩)
  rw [e1_la2_logUnipotent_pow hu, boundary_log_squareZero N hN]

/-- The degree-`c` transport is the transvection with coefficient `c`.
Source: G34 v1.5, Lemma 8.2; the square-zero Picard–Lefschetz formula. -/
theorem boundary_squareZero_power (N : Module.End K E) (hN : N * N = 0)
    (c : ℕ) : (1 + N) ^ c = 1 + c • N := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ih, add_mul, mul_add, one_mul, one_mul,
      mul_add, mul_one, smul_mul_assoc, hN, smul_zero, add_zero,
      succ_nsmul]
    abel

#print axioms boundary_exp_squareZero
#print axioms boundary_log_squareZero
#print axioms boundary_log_squareZero_power
#print axioms boundary_squareZero_power
end HodgeLean.Foundations.Program
