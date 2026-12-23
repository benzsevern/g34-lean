module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafTensorComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor map of sheaf complexes is obtained by sheafifying the presheaf tensor map. -/
def additiveSheafTensorComplexMap (Y : TopCat.{0})
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : I ⟶ I') (g : J ⟶ J') :
    additiveSheafTensorComplex Y I J ⟶ additiveSheafTensorComplex Y I' J' :=
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  (additiveSheafificationComplexFunctor Y).map
    (additiveTensorPresheafComplexMap Y (R.map f) (R.map g))

end HodgeLean.Foundations.Motives
