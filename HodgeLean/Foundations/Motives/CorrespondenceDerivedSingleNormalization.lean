module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCohomologyNormalization

@[expose] public section

/-! # Exact functors and single-degree normalizations
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

set_option backward.isDefEq.respectTransparency false in
/-- An exact functor transports a complex normalization to the corresponding derived single-degree normalization. -/
theorem derivedSingle_normalization
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : CochainComplex C ℤ} {L : CochainComplex D ℤ} {A : C} {B : D}
    (i : K ≅ (CochainComplex.singleFunctor C 0).obj A)
    (j : L ≅ (CochainComplex.singleFunctor D 0).obj B)
    (u : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L)
    (c : F.obj A ⟶ B)
    (h : u ≫ j.hom = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app A ≫
      (CochainComplex.singleFunctor D 0).map c) :
    F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map u ≫ DerivedCategory.Q.map j.hom =
      F.mapDerivedCategory.map (DerivedCategory.Q.map i.hom) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app A ≫
        (DerivedCategory.singleFunctor D 0).map c := by
  rw [← DerivedCategory.Q.map_comp, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← F.mapDerivedCategoryFactors_hom_naturality_assoc]
  congr 1
  rw [← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

end HodgeLean.Foundations.Motives
