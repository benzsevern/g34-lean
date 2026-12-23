module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexMapComposition

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Total tensor maps preserve the two identity maps. -/
theorem tensorComplexMap_id
    {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive C₁] [Preadditive C₂] [Preadditive D]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ A, (F.obj A).Additive]
    (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K₁ K₂ F c] :
    mapBifunctorMap (𝟙 K₁) (𝟙 K₂) F c = 𝟙 (mapBifunctor K₁ K₂ F c) := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  simp

end HodgeLean.Foundations.Motives
