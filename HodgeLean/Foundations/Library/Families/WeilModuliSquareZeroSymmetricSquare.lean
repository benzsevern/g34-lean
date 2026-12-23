module

public import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquareProofs

/-! # Tensor squares of symmetric lifts on an abelian scheme

The comparison is over a finite complex trivial square-zero extension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquare

/-- Symmetric invertible lines with isomorphic restrictions to the complex fibre have isomorphic
tensor squares. Source: Stacks Project (2026), Lemma 37.4.1, Tag 0C6R, and Ribeiro–Rosengarten,
arXiv:2506.17393v2, Lemma 3.4 (degree-one Künneth). Flatness identifies the square-zero ideal with
`𝒪_Z ⊗_ℂ V`. Under degree-one Künneth, addition pulls a class `x` back to `(x, x)`, as seen by
restricting to the two axes. Pullback along `(1, [-1])` gives `x + [-1]^*x = 0` since addition on
this pair is the constant zero section. Thus inversion acts by minus one on the Picard kernel
containing `P = M ⊗ N⁻¹`. Symmetry gives `P ≅ P⁻¹`, so its square is trivial. -/
theorem tensor_square_iso_of_symmetric_lifts
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
    {g d n : ℕ} (X : PolarisedAbelianScheme g d n (TrivSqZeroExt ℂ V))
    {Z : Scheme.{0}} {f₀ : Z ⟶ Spec (CommRingCat.of ℂ)} (c : Z ⟶ X.A)
    (hc : IsPullback c f₀ X.f (SquareZero.basePoint ℂ V))
    (M N : X.A.Modules) (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N)
    (hsM : Polarisation.IsSymmetric X.f X.L M) (hsN : Polarisation.IsSymmetric X.f X.L N)
    (h₀ : Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj N)) :
    Nonempty (M ⊗ M ≅ N ⊗ N) :=
  tensor_square_iso_of_symmetric_lifts_aux X c hc M N hM hN hsM hsN h₀

#print axioms tensor_square_iso_of_symmetric_lifts

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquare
