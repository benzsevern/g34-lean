module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The actual tensor complex of additive sheaves, formed by sheafifying the underlying presheaf tensor. -/
def additiveSheafTensorComplex (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ :=
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  (additiveSheafificationComplexFunctor Y).obj (additiveTensorPresheafComplex Y (R.obj I) (R.obj J))

end HodgeLean.Foundations.Motives
