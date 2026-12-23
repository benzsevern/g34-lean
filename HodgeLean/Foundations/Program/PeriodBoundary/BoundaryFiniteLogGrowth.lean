module

public import HodgeLean.Foundations.Program.MonodromyLinearProofs

@[expose] public section

/-! # Finite logarithm bounds from power growth -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- Bounds on the first powers of an operator control finite differences
of its orbit, without an operator norm or a binomial expansion.
Source: Schmid, Invent. Math. 22 (1973), §4, finite logarithms; the
finite-difference identity for powers of `U - 1`. -/
theorem boundary_sub_one_pow_action_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : Module.End ℂ H) (d : ℕ) (M : ℝ) (x : H)
    (h : ∀ k : ℕ, k ≤ d → ‖(U ^ k) x‖ ≤ M * ‖x‖) (r : ℕ) (hr : r ≤ d) :
    ‖((U - 1) ^ r) x‖ ≤ (2 : ℝ) ^ r * M * ‖x‖ := by
  have hp : ∀ r k : ℕ, r + k ≤ d →
      ‖((U - 1) ^ r) ((U ^ k) x)‖ ≤ (2 : ℝ) ^ r * M * ‖x‖ := by
    intro r
    induction r with
    | zero =>
      intro k hk
      simpa only [zero_add, pow_zero, Module.End.one_apply, one_mul] using h k (by simpa using hk)
    | succ r ih =>
      intro k hk
      have he : ((U - 1) ^ (r + 1)) ((U ^ k) x) =
          ((U - 1) ^ r) ((U ^ (k + 1)) x) - ((U - 1) ^ r) ((U ^ k) x) := by
        rw [pow_succ (U - 1) r, Module.End.mul_apply, LinearMap.sub_apply,
          Module.End.one_apply, map_sub, pow_succ' U k, Module.End.mul_apply]
      rw [he]
      calc
        _ ≤ ‖((U - 1) ^ r) ((U ^ (k + 1)) x)‖ + ‖((U - 1) ^ r) ((U ^ k) x)‖ :=
          norm_sub_le _ _
        _ ≤ (2 : ℝ) ^ r * M * ‖x‖ + (2 : ℝ) ^ r * M * ‖x‖ :=
          add_le_add (ih (k + 1) (by omega)) (ih k (by omega))
        _ = (2 : ℝ) ^ (r + 1) * M * ‖x‖ := by rw [pow_succ]; ring
  simpa only [pow_zero, Module.End.one_apply] using hp r 0 (by simpa using hr)

#print axioms boundary_sub_one_pow_action_bound

/-- The finite logarithm is bounded by a dimension-dependent linear
combination of bounds for the first powers of its argument.
Source: Schmid, Invent. Math. 22 (1973), §4, the finite unipotent logarithm. -/
theorem boundary_logUnipotent_action_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Module.Finite ℂ H]
    (U : Module.End ℂ H) (M : ℝ) (x : H)
    (h : ∀ k : ℕ, k ≤ Module.finrank ℂ H → ‖(U ^ k) x‖ ≤ M * ‖x‖) :
    ‖e1_logUnipotent U x‖ ≤
      (∑ j ∈ Finset.range (Module.finrank ℂ H),
        ‖(-1 : ℂ) ^ j / (j + 1)‖ * (2 : ℝ) ^ (j + 1)) * M * ‖x‖ := by
  classical
  unfold e1_logUnipotent
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  calc
    _ ≤ ∑ j ∈ Finset.range (Module.finrank ℂ H),
        ‖((-1 : ℂ) ^ j / (j + 1)) • (((U - 1) ^ (j + 1)) x)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (Module.finrank ℂ H),
        (‖(-1 : ℂ) ^ j / (j + 1)‖ * (2 : ℝ) ^ (j + 1)) * M * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul]
      have hjd : j + 1 ≤ Module.finrank ℂ H := by
        have := Finset.mem_range.mp hj
        omega
      calc
        _ ≤ ‖(-1 : ℂ) ^ j / (j + 1)‖ * ((2 : ℝ) ^ (j + 1) * M * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (boundary_sub_one_pow_action_bound U (Module.finrank ℂ H) M x h (j + 1) hjd)
            (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

#print axioms boundary_logUnipotent_action_bound
end HodgeLean.Foundations.Program
