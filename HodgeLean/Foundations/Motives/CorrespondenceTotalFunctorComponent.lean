module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedFunctorSumInverse
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Degreewise comparison between applying an additive functor and forming a total complex. -/
def additiveFunctorTotalComponentIso {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    (j : J) :
    F.obj ((K.total c).X j) ≅
      ((HomologicalComplex₂.total
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c).X j) := by
  letI : GradedObject.HasMap (fun i => F.obj (K.toGradedObject i))
      (ComplexShape.π c₁ c₂ c) :=
    inferInstanceAs (HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c)
  exact gradedFunctorSumIso F K.toGradedObject (ComplexShape.π c₁ c₂ c) j

end HodgeLean.Foundations.Motives
