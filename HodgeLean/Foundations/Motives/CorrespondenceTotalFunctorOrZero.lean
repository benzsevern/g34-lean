module

public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorInclusion

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The total comparison respects summand inclusions with arbitrary target degree. -/
theorem additiveFunctorTotalComponentIso_ιOrZero_inv {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    (i₁ : I₁) (i₂ : I₂) (j : J) :
    HomologicalComplex₂.ιTotalOrZero
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c i₁ i₂ j ≫
      (additiveFunctorTotalComponentIso F c K j).inv = F.map (K.ιTotalOrZero c i₁ i₂ j) := by
  by_cases h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j
  · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h]
    exact additiveFunctorTotalComponentIso_ι_inv F c K i₁ i₂ j h
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp, F.map_zero]

end HodgeLean.Foundations.Motives
