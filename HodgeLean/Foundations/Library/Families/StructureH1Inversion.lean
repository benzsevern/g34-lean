module

public import HodgeLean.Foundations.Library.Families.StructureH1InversionProofs

/-! # Inversion on degree-one structure sheaf cohomology

The sign formula follows from the abelian scheme structure over an affine base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open HodgeLean.Foundations.Program (RelativeAbelianScheme)

universe u

namespace HodgeLean.Foundations.Library.Families.StructureH1Kunneth

open WeilModuliSmallLiftAxisH1 (StructureH1 structureH1Pullback)

/-- Inversion on a relative abelian scheme over an affine base acts by negation on
degree-one structure sheaf cohomology.
Source: `foundation-weil-symsquare.md` at `61febd5917`, §4 (the two identity axes,
joint injectivity and pullback along `(id, i)`). The moduli setting is G34 v1.5, §2.1.
The dual abelian variety gives provenance in Mumford, *Abelian Varieties* (1970), §8. -/
theorem structureH1_pullback_inv_eq_neg {S : Scheme.{u}} [IsAffine S]
    (A : RelativeAbelianScheme S) (x : StructureH1 A.total.left) :
    structureH1Pullback ι[A.total].left x = -x :=
  structureH1_pullback_inv_eq_neg_aux A x

#print axioms structureH1_pullback_inv_eq_neg

end HodgeLean.Foundations.Library.Families.StructureH1Kunneth
