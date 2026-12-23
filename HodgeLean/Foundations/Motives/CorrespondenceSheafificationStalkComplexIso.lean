module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationStalkIso
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorAdditive
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkAdditive

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Sheafification preserves actual stalk complexes, naturally in presheaf complexes. -/
def additiveSheafificationStalkComplexIso (Y : TopCat.{0}) (x : Y) :
    (additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ) ≅
      additiveSheafificationComplexFunctor Y ⋙
        (additiveSheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ) :=
  NatIso.mapHomologicalComplex (additiveSheafificationStalkIso Y x) (.up ℕ) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (additiveSheafificationFunctor Y ⋙ additiveSheafStalkFunctor Y x)) (.up ℕ)).symm

end HodgeLean.Foundations.Motives
