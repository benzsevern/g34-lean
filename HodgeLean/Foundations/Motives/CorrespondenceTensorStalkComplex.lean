module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkBicomplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorIso

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Stalks commute with total integer tensor products of actual additive presheaf complexes. -/
def additiveTensorStalkComplexIso (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (x : Y) :
    ((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj
      (additiveTensorPresheafComplex Y K L) ≅
    (additiveGroupTensorBicomplex
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj K)
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).obj L)).total
        (.up ℕ) :=
  additiveFunctorTotalIso (additivePresheafStalkFunctor Y x) (.up ℕ)
      (additiveTensorPresheafBicomplex Y K L) ≪≫
    HomologicalComplex₂.total.mapIso (additiveTensorStalkBicomplexIso Y K L x) (.up ℕ)

end HodgeLean.Foundations.Motives
