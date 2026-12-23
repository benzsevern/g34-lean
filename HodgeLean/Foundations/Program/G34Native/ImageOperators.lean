module

public import HodgeLean.Foundations.Program.G34Native.ProjectorPeriods
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

/-! # The quadratic action on an image lattice

A commuting deck operator restricts to the specified image, with its original square
and its original adjoint equation for the restricted intersection form.
-/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type*} [AddCommGroup Λ]

/-- Restriction of a commuting operator to the actual image lattice.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1. -/
def imageOperator (a j : Λ →+ Λ) (hcomm : ∀ x, a (j x) = j (a x)) :
    a.range →+ a.range where
  toFun x := ⟨j x, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨j y, (hcomm y).trans (congrArg j hy)⟩⟩
  map_zero' := Subtype.ext j.map_zero
  map_add' x y := Subtype.ext (j.map_add x y)

example (a j : Λ →+ Λ) (hcomm : ∀ x, a (j x) = j (a x)) (x : a.range) :
    (imageOperator a j hcomm x : Λ) = j x := rfl

/-- Restriction preserves the quadratic equation of the deck operator.
Source: Birkenhake–Lange, §§5.3, 12.1; restriction of an endomorphism. -/
theorem imageOperator_sq (a j : Λ →+ Λ) (hcomm : ∀ x, a (j x) = j (a x))
    (d : ℤ) (hj : ∀ x, j (j x) = d • x) (x : a.range) :
    imageOperator a j hcomm (imageOperator a j hcomm x) = d • x :=
  Subtype.ext (hj x)

/-- The original skew-adjoint equation restricts without changing scale or sign.
Source: Birkenhake–Lange, §§5.1, 12.1 (restriction of the Rosati equation). -/
theorem imageOperator_skew (a j : Λ →+ Λ) (hcomm : ∀ x, a (j x) = j (a x))
    (Q : LinearMap.BilinForm ℤ Λ) (hj : ∀ x y, Q (j x) y = -Q x (j y))
    (x y : a.range) :
    Q (imageOperator a j hcomm x) y = -Q x (imageOperator a j hcomm y) :=
  hj x y

/-- The rational H¹ inclusion intertwines the restricted action with precomposition on the
curve's rational periods, with the same denominator as the primitive projector.
Source: Birkenhake–Lange, §§1.2, 12.1 (contravariance of H¹). -/
theorem imageOperator_characters (a j : Λ →+ Λ)
    (hcomm : ∀ x, a (j x) = j (a x)) (N : ℕ) (χ : a.range →+ ℚ) :
    imageCharacterExtension a N (χ.comp (imageOperator a j hcomm)) =
      (imageCharacterExtension a N χ).comp j := by
  ext x
  change (N : ℚ)⁻¹ * χ (imageOperator a j hcomm (a.rangeRestrict x)) =
    (N : ℚ)⁻¹ * χ (a.rangeRestrict (j x))
  congr 2
  exact Subtype.ext (hcomm x).symm

end HodgeLean.Foundations.Program.G34Native
