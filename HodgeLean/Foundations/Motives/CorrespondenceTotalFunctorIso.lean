module

public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorDifferential

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Applying a colimit-preserving additive functor commutes with bicomplex totalization. -/
def additiveFunctorTotalIso {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    :
    (F.mapHomologicalComplex c).obj (K.total c) ≅
      HomologicalComplex₂.total
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun j => (additiveFunctorTotalComponentIso F c K j).symm)
    (by intro i j hij; exact additiveFunctorTotalComponentIso_inv_d F c K i j)).symm

end HodgeLean.Foundations.Motives
