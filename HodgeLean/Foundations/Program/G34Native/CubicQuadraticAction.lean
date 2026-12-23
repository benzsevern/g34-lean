module

public import HodgeLean.Foundations.Program.G34Native.QuadraticSaturatedSupport

@[expose] public section

/-! # Quadratic action on the nontrivial part of a cubic central action -/
set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- The square of the difference of the two cubic actions retains the invariant-part term.
Source: Serre, Linear Representations of Finite Groups, §6; the relation z³ = 1. -/
theorem cubic_difference_square {A : Type*} [Ring A] (z : A) (hz : z ^ 3 = 1) :
    (z - z ^ 2) ^ 2 = (1 + z + z ^ 2) - 3 := by
  have h4 : z ^ 4 = z := by
    rw [show 4 = 3 + 1 from rfl, pow_add, hz, one_mul, pow_one]
  calc
    (z - z ^ 2) ^ 2 = z ^ 4 - 2 * z ^ 3 + z ^ 2 := by noncomm_ring
    _ = (1 + z + z ^ 2) - 3 := by
      rw [h4, hz]
      simp only [show (2 : A) = 1 + 1 by norm_num,
        show (3 : A) = 1 + 1 + 1 by norm_num]
      noncomm_ring

/-- Killing the cubic invariant part on the numerator image gives the quadratic equation
on the saturated image; no equation on the whole ambient lattice is required.
Source: Serre, §6; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1. -/
theorem cubic_difference_square_on_projector {Λ : Type} [AddCommGroup Λ]
    [Module.IsTorsionFree ℤ Λ] (a z : AddMonoid.End Λ) (N : ℕ) (hN : N ≠ 0)
    (hz : z ^ 3 = 1) (ha : ∀ x, a x + z (a x) + z (z (a x)) = 0)
    (x : projectorLattice a N) :
    (z - z ^ 2) ((z - z ^ 2) x) = (-3 : ℤ) • (x : Λ) := by
  apply projectorLattice_quadratic_of_image a (z - z ^ 2) N hN (-3)
  intro u
  have he := congrArg (fun f : AddMonoid.End Λ ↦ f (a u)) (cubic_difference_square z hz)
  change (z - z ^ 2) ((z - z ^ 2) (a u)) =
    a u + z (a u) + z (z (a u)) - (3 : ℕ) • a u at he
  rw [ha u] at he
  simp only [zero_sub, show (-3 : ℤ) = -(1 + 1 + 1) by norm_num,
    neg_smul, add_smul, one_smul, show (3 : ℕ) = 1 + 1 + 1 by norm_num,
    add_nsmul, one_nsmul] at he ⊢
  convert he using 1 <;> rfl


#print axioms cubic_difference_square
#print axioms cubic_difference_square_on_projector
end HodgeLean.Foundations.Program.G34Native
