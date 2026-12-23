module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives

/-- Actual tensoring of global sections is bilinear over the integers. -/
def additiveSheafTensorGlobalSectionBilinear (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    (I.X p).obj.obj (op ⊤) →ₗ[ℤ] (J.X q).obj.obj (op ⊤) →ₗ[ℤ]
      ((additiveSheafTensorComplex Y I J).X (p + q)).obj.obj (op ⊤) :=
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let K := R.obj I
  let L := R.obj J
  let T := additiveTensorPresheafComplex Y K L
  let u := ((additivePresheafComplexSheafificationUnit Y T).f (p + q)).app (op ⊤)
  let i := (additiveTensorPresheafComplexInclusion Y K L p q (p + q) rfl).app (op ⊤)
  (TensorProduct.mk ℤ _ _).compr₂ (u.hom.toIntLinearMap.comp i.hom.toIntLinearMap)

end HodgeLean.Foundations.Motives
