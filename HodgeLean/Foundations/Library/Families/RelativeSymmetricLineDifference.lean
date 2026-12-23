module

public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceProofs

/-! # Fixed-point action on a symmetric tensor difference

The induced lift gives a ratio of the two fibre scalars at a fixed complex point.
The caller supplies the two lifts and the fixed point.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

/-- The specified lift on the tensor difference acts by the ratio of the two fixed scalars.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3, for the
fixed-point actions, and Mumford, *Abelian Varieties* (1970), §8, for tensor differences.
The ratio follows from evaluation on the dual factor. -/
theorem fixedLineAction_tensorDifference_scalar {Y : Scheme} (L M : Line Y) (i : Y ⟶ Y)
    (φL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (φM : (Scheme.Modules.pullback i).obj M.module ≅ M.module)
    (x : Spec ↧ℂ ⟶ Y) (hx : x ≫ i = x)
    (eL : (L.pullback x).module ≅ unit (Spec ↧ℂ))
    (eM : (M.pullback x).module ≅ unit (Spec ↧ℂ))
    (eD : ((L.tensor M.dual).pullback x).module ≅ unit (Spec ↧ℂ)) :
    complexFrameScalar eD (fixedLineAction (L.tensor M.dual) i x hx
      (tensorDifferenceLift L M i φL φM)) =
      complexFrameScalar eL (fixedLineAction L i x hx φL) *
        (complexFrameScalar eM (fixedLineAction M i x hx φM))⁻¹ :=
  fixedLineAction_tensorDifference_scalar_aux L M i φL φM x hx eL eM eD

#print axioms fixedLineAction_tensorDifference_scalar

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
