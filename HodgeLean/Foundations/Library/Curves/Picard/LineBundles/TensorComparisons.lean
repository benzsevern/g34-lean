module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport

@[expose] public section

/-! # Tensor comparisons for actual module sheaves

Comparisons are induced from sectionwise tensor operations by sheafification.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Symmetry of the literal sheafified tensor product. -/
def tensorSymmetry {X : Scheme} (M N : X.Modules) : tensor M N ≅ tensor N M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (BraidedCategory.braiding
      (show PresheafOfModulesOfCommRing X.presheaf from M.val)
      (show PresheafOfModulesOfCommRing X.presheaf from N.val))

/-- The right unit comparison of the sheafified tensor product. -/
def tensorRightUnit {X : Scheme} (M : X.Modules) : tensor M (unit X) ≅ M :=
  tensorSymmetry M (unit X) ≪≫ tensorUnit M

/-- Tensor a pulled-back isomorphism with an unchanged actual module. -/
def tensorPullbackIsoLeft {X Y : Scheme} (q : X ⟶ Y) {M N : Y.Modules}
    (e : M ≅ N) (P : X.Modules) :
    tensor ((Scheme.Modules.pullback q).obj M) P ≅
      tensor ((Scheme.Modules.pullback q).obj N) P :=
  tensorIso ((Scheme.Modules.pullback q).mapIso e) (Iso.refl P)

end HodgeLean.Foundations.Curves.Picard.LineBundles
