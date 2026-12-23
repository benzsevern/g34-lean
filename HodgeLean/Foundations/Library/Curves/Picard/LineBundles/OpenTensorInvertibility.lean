module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RestrictTensorGenerators
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorUnit

@[expose] public section

/-! # Invertibility of the actual tensor comparison on prescribed open frames

The actual open comparison is detected by its local section generators.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual pullback tensor comparison is invertible on an open with prescribed module frames. -/
theorem pullbackTensorHom_isIso_openOnFrame {X : Scheme} {M N : X.Modules}
    (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (eM : M.restrict U.ι ≅ unit U.toScheme) (eN : N.restrict U.ι ≅ unit U.toScheme) :
    IsIso (pullbackTensorHom U.ι M N) := by
  let E := Scheme.Modules.restrictFunctorIsoPullback U.ι
  haveI : IsIso (restrictTensorHom U.ι M N) := restrictTensorHom_isIso_on_frame F G eM eN
  haveI : IsIso (tensorMap (E.app M).inv (E.app N).inv) := tensorMap_isIso _ _
  haveI : IsIso ((E.app (tensor M N)).hom ≫ pullbackTensorHom U.ι M N ≫
      tensorMap (E.app M).inv (E.app N).inv) :=
    inferInstanceAs (IsIso (restrictTensorHom U.ι M N))
  haveI : IsIso (pullbackTensorHom U.ι M N ≫ tensorMap (E.app M).inv (E.app N).inv) :=
    IsIso.of_isIso_comp_left (E.app (tensor M N)).hom _
  exact IsIso.of_isIso_comp_right _ (tensorMap (E.app M).inv (E.app N).inv)

end HodgeLean.Foundations.Curves.Picard.LineBundles
