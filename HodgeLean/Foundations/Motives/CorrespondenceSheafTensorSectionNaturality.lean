module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorComplexMap
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondenceTensorGlobalSectionNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationComplexUnitNaturality

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor map of sheaf complexes preserves global pure tensor sections. -/
theorem additiveSheafTensorGlobalSection_naturality (Y : TopCat.{0})
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : I ⟶ I') (g : J ⟶ J') (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤)) (b : (J.X q).obj.obj (op ⊤)) :
    ((additiveSheafTensorComplexMap Y f g).f (p + q)).hom.app (op ⊤)
      (additiveSheafTensorGlobalSection Y I J p q a b) =
    additiveSheafTensorGlobalSection Y I' J' p q
      ((f.f p).hom.app (op ⊤) a) ((g.f q).hom.app (op ⊤) b) := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let t := additiveTensorPresheafComplexMap Y (R.map f) (R.map g)
  have h := additivePresheafComplexSheafificationUnit_naturality Y t
  have he := congrArg (fun u => (u.f (p + q)).app (op ⊤)
    (additiveTensorPresheafGlobalSection Y (R.obj I) (R.obj J) p q a b)) h
  change ((additiveSheafTensorComplexMap Y f g).f (p + q)).hom.app (op ⊤)
    (additiveSheafTensorGlobalSection Y I J p q a b) =
    ((additivePresheafComplexSheafificationUnit Y
      (additiveTensorPresheafComplex Y (R.obj I') (R.obj J'))).f (p + q)).app (op ⊤)
        (((additiveTensorPresheafComplexMap Y (R.map f) (R.map g)).f (p + q)).app (op ⊤)
          (additiveTensorPresheafGlobalSection Y (R.obj I) (R.obj J) p q a b)) at he
  rw [additiveTensorPresheafGlobalSection_naturality] at he
  exact he

end HodgeLean.Foundations.Motives
