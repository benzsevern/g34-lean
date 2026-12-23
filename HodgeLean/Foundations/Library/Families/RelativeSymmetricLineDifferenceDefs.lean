module

public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackContraction
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorCancellation

/-! # Actual tensor-difference lifts and scalars in a complex fibre frame -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

/-- The lift on the tensor difference uses the dual of the inverse lift on the denominator.
Pullback evaluation followed by cancellation gives the dual comparison.
Source: Mumford, *Abelian Varieties* (1970), §8, for tensor differences under pullback. -/
def tensorDifferenceLift {Y : Scheme} (L M : Line Y) (i : Y ⟶ Y)
    (φL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (φM : (Scheme.Modules.pullback i).obj M.module ≅ M.module) :
    (Scheme.Modules.pullback i).obj (L.tensor M.dual).module ≅ (L.tensor M.dual).module :=
  let dualLift := cancelTensorRight (M.dual.pullback i) M.dual M
    (tensorIso (Iso.refl (M.dual.pullback i).module) φM.symm ≪≫ M.pullbackDualContraction i ≪≫
      (tensorSymmetry M.dual.module M.module ≪≫ M.contraction).symm)
  pullbackTensorIso i L M.dual ≪≫ tensorIso φL dualLift

/-- The scalar of an actual fibre automorphism in a specified structure-module frame.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3,
for the scalar of a symmetric lift at a fixed point. -/
def complexFrameScalar {M : (Spec ↧ℂ).Modules} (frame : M ≅ unit (Spec ↧ℂ))
    (action : M ≅ M) : ℂˣ :=
  Units.map (Scheme.ΓSpecIso ↧ℂ).hom.hom
    (frameScalar (frame.symm ≪≫ action ≪≫ frame) ⊤)

#print axioms tensorDifferenceLift
#print axioms complexFrameScalar

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
