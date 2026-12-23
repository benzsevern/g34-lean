module

public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorComponent

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The total comparison carries a literal summand inclusion to its image under the functor. -/
theorem additiveFunctorTotalComponentIso_ι_inv {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    (i₁ : I₁) (i₂ : I₂) (j : J) (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j) :
    HomologicalComplex₂.ιTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c i₁ i₂ j h ≫
      (additiveFunctorTotalComponentIso F c K j).inv = F.map (K.ιTotal c i₁ i₂ j h) := by
  letI : GradedObject.HasMap (fun i => F.obj (K.toGradedObject i))
      (ComplexShape.π c₁ c₂ c) :=
    inferInstanceAs (HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c)
  exact gradedFunctorSumIso_ι_inv F K.toGradedObject (ComplexShape.π c₁ c₂ c) (i₁, i₂) j h

end HodgeLean.Foundations.Motives
