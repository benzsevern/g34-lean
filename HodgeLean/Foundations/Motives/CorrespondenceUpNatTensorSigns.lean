module

public import Mathlib.Algebra.Homology.ComplexShapeSigns

@[expose] public section

/-! # Tensor signs for natural-number-indexed cochain complexes
-/
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The usual degree sign gives the tensor signs for natural-number cochain degrees. -/
instance deRhamUpNatTensorSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r hpq := by
    change p + 1 = q at hpq
    change p + r + 1 = q + r
    omega
  add_rel p q r hpq := by
    change p + 1 = q at hpq
    change r + p + 1 = r + q
    omega
  ε'_succ p q hpq := by
    change p + 1 = q at hpq
    subst q
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_succ, mul_neg, mul_one]

end HodgeLean.Foundations.Motives
