module

public import HodgeLean.Foundations.Program.MonodromyLinear

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem LimitMixedHodgeLmhs_logUnipotent_sq_eq_zero {A : Module.End K V}
    (hA : (A - 1) ^ 2 = 0) :
    e1_logUnipotent A ^ 2 = 0 := by
  let X : Module.End K V := A - 1
  have hpow (n : ℕ) (hn : 2 ≤ n) : X ^ n = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, show X ^ 2 = 0 by simpa [X] using hA, zero_mul]
  rw [pow_two, e1_logUnipotent, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [smul_mul_smul, ← pow_add]
  simp only [smul_eq_zero]
  right
  apply hpow
  omega

end HodgeLean.Foundations.Program
