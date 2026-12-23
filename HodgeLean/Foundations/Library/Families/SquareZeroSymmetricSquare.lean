module

public import HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquareProofs

/-! # Tensor squares of symmetric lifts over an affine square-zero base

An implication from symmetry, rigidification at the identity and agreement on
the base change to a square-zero closed subscheme. The conclusion compares the
tensor squares in arbitrary characteristic.
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj MonoidalCategory
open HodgeLean.Foundations.Program (RelativeAbelianScheme)

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquare

/-- Two symmetric invertible modules on an abelian scheme over an affine base have
isomorphic tensor squares if they are rigidified at the identity and become isomorphic
over a square-zero closed subscheme of the base.
Source: `foundation-weil-symsquare.md` at `61febd5917`, §2, item 4 (checked against source),
using the square-zero units sequence of Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R). -/
public theorem tensor_square_iso_of_symmetric_lifts_of_affine_square_zero
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hsq : σ.ker ^ 2 = ⊥)
    {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀} (h : IsPullback r p₀ A.total.hom σ)
    (M N : A.total.left.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    (heM : Nonempty ((Scheme.Modules.pullback η[A.total].left).obj M ≅ 𝟙_ S.Modules))
    (heN : Nonempty ((Scheme.Modules.pullback η[A.total].left).obj N ≅ 𝟙_ S.Modules))
    (hiM : Nonempty ((Scheme.Modules.pullback ι[A.total].left).obj M ≅ M))
    (hiN : Nonempty ((Scheme.Modules.pullback ι[A.total].left).obj N ≅ N))
    (h₀ : Nonempty ((Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)) :
    Nonempty (M ⊗ M ≅ N ⊗ N) :=
  tensor_square_iso_of_symmetric_lifts_of_affine_square_zero_aux A hsq h M N hM hN
    heM heN hiM hiN h₀

#print axioms tensor_square_iso_of_symmetric_lifts_of_affine_square_zero

end HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquare
