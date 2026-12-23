module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffineProofs

/-!
# Affine opens under square-zero thickenings

A closed immersion with square-zero kernel preserves and reflects affineness
of opens by inverse image. The scope is the implication from the square-zero
condition on affine sections of the kernel.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine

universe u

/-- An open of the ambient scheme is affine if and only if its inverse image
under a square-zero closed immersion is affine.
Source: Stacks Project (2026), Lemma 37.2.3 (Tag 06AD, checked against source). -/
theorem isAffineOpen_iff_preimage_of_squareZero {Z Y : Scheme.{u}}
    (i : Z ⟶ Y) [IsClosedImmersion i]
    (hsq : ∀ U : Y.affineOpens, i.ker.ideal U * i.ker.ideal U = ⊥)
    (V : Y.Opens) : IsAffineOpen V ↔ IsAffineOpen (i ⁻¹ᵁ V) :=
  isAffineOpen_iff_preimage_of_squareZero_aux i hsq V

#print axioms isAffineOpen_iff_preimage_of_squareZero

end HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
