module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondenceTensorGlobalSectionNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationComplexUnitNaturality

@[expose] public section

/-! # The actual tensor comparison on global pure tensor sections
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Applying the actual tensor comparison to a sheafified pure tensor gives the tensor of the compared sections. -/
theorem additivePresheafTensorComparison_globalSection (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J)
    (p q : ℕ) (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤)) :
    ((additivePresheafTensorComparison Y K L I J f g).f (p + q)).hom.app (op ⊤)
      (((additivePresheafComplexSheafificationUnit Y
        (additiveTensorPresheafComplex Y K L)).f (p + q)).app (op ⊤)
          (additiveTensorPresheafGlobalSection Y K L p q a b)) =
    additiveSheafTensorGlobalSection Y I J p q
      (((additivePresheafComplexToSheaf Y K I f).f p).app (op ⊤) a)
      (((additivePresheafComplexToSheaf Y L J g).f q).app (op ⊤) b) := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let t := additiveTensorPresheafComplexMap Y
    (additivePresheafComplexToSheaf Y K I f)
    (additivePresheafComplexToSheaf Y L J g)
  have h := additivePresheafComplexSheafificationUnit_naturality Y t
  have he := congrArg (fun u => (u.f (p + q)).app (op ⊤)
    (additiveTensorPresheafGlobalSection Y K L p q a b)) h
  change ((additivePresheafTensorComparison Y K L I J f g).f (p + q)).hom.app (op ⊤)
    (((additivePresheafComplexSheafificationUnit Y
      (additiveTensorPresheafComplex Y K L)).f (p + q)).app (op ⊤)
        (additiveTensorPresheafGlobalSection Y K L p q a b)) =
    ((additivePresheafComplexSheafificationUnit Y
      (additiveTensorPresheafComplex Y (R.obj I) (R.obj J))).f (p + q)).app (op ⊤)
        ((t.f (p + q)).app (op ⊤)
          (additiveTensorPresheafGlobalSection Y K L p q a b)) at he
  rw [additiveTensorPresheafGlobalSection_naturality] at he
  exact he

end HodgeLean.Foundations.Motives
