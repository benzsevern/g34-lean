module

public import Mathlib.Algebra.Homology.BifunctorHomotopy

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Total tensor maps respect simultaneous composition in both arguments. -/
theorem tensorComplexMap_comp
    {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive C₁] [Preadditive C₂] [Preadditive D]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ A, (F.obj A).Additive]
    (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    {K₁ L₁ M₁ : HomologicalComplex C₁ c₁}
    {K₂ L₂ M₂ : HomologicalComplex C₂ c₂}
    [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]
    [HasMapBifunctor M₁ M₂ F c]
    (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ M₁) (f₂ : K₂ ⟶ L₂) (g₂ : L₂ ⟶ M₂) :
    mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c =
      mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  simp only [HomologicalComplex.comp_f, Category.assoc, ι_mapBifunctorMap_assoc,
    ι_mapBifunctorMap, Functor.map_comp, NatTrans.comp_app]
  rw [← Category.assoc ((F.obj (L₁.X i₁)).map (f₂.f i₂)),
    (F.map (g₁.f i₁)).naturality]
  simp only [Category.assoc]

end HodgeLean.Foundations.Motives
