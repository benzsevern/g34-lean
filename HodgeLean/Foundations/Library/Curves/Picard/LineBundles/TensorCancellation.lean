module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorAssociativity
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorComparisons

@[expose] public section

/-! # Cancellation of actual line tensor factors

The constructed reciprocal and actual iterated tensor comparison remove a factor.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Tensor evaluation removes a line factor followed by its reciprocal. -/
def tensorRightCancellation {X : Scheme} (L Q : Line X) :
    tensor (tensor L.module Q.module) Q.dual.module ≅ L.module :=
  L.tensorAssociator Q Q.dual ≪≫ tensorIso (Iso.refl L.module) Q.contraction ≪≫
    tensorRightUnit L.module

/-- An actual isomorphism after tensoring by a line gives an isomorphism before tensoring. -/
def cancelTensorRight {X : Scheme} (L M Q : Line X)
    (e : tensor L.module Q.module ≅ tensor M.module Q.module) : L.module ≅ M.module :=
  (tensorRightCancellation L Q).symm ≪≫ tensorIso e (Iso.refl Q.dual.module) ≪≫
    tensorRightCancellation M Q

end HodgeLean.Foundations.Curves.Picard.LineBundles
