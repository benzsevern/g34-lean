module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafTensorComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives

/-- A pure tensor of two actual global sections gives a section of the actual sheaf tensor complex. -/
def additiveSheafTensorGlobalSection (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤)) (b : (J.X q).obj.obj (op ⊤)) :
    ((additiveSheafTensorComplex Y I J).X (p + q)).obj.obj (op ⊤) :=
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  ((additivePresheafComplexSheafificationUnit Y
    (additiveTensorPresheafComplex Y (R.obj I) (R.obj J))).f (p + q)).app (op ⊤)
      (additiveTensorPresheafGlobalSection Y (R.obj I) (R.obj J) p q a b)

end HodgeLean.Foundations.Motives
