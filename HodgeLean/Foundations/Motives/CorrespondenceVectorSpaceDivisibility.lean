module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.GroupTheory.Divisible

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Motives

/-- Division by nonzero integers in a vector space over a characteristic zero field. -/
@[instance_reducible] def vectorSpaceIntegerDivision (K V : Type*)
    [DivisionRing K] [CharZero K] [AddCommGroup V] [Module K V] : DivisibleBy V ℤ :=
  divisibleByOfSMulRightSurj V ℤ fun {n} hn a => by
    refine ⟨(n : K)⁻¹ • a, ?_⟩
    dsimp only
    rw [← Int.cast_smul_eq_zsmul K, smul_smul,
      mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

end HodgeLean.Foundations.Motives
