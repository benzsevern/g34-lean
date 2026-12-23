module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafBicomplexMap

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual tensor complex maps are totalizations of the actual tensor bicomplex maps. -/
def additiveTensorPresheafComplexMap (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') :
    additiveTensorPresheafComplex Y K L ⟶ additiveTensorPresheafComplex Y K' L' :=
  HomologicalComplex₂.total.map (additiveTensorPresheafBicomplexMap Y f g) (.up ℕ)

end HodgeLean.Foundations.Motives
