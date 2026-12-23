module

public import HodgeLean.Foundations.Motives.CorrespondenceDerivedSingleNormalization

@[expose] public section

/-! # Inverse source normalization for exact functors
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the normalized derived square gives the source transport map. -/
theorem derivedSingle_inverse_normalization
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : CochainComplex C ℤ} {L : CochainComplex D ℤ} {A : C} {B : D}
    (i : K ≅ (CochainComplex.singleFunctor C 0).obj A)
    (j : L ≅ (CochainComplex.singleFunctor D 0).obj B)
    (u : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L)
    (c : F.obj A ≅ B)
    (h : u.hom ≫ j.hom = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app A ≫
      (CochainComplex.singleFunctor D 0).map c.hom) :
    DerivedCategory.Q.map j.inv ≫ DerivedCategory.Q.map u.inv ≫
        F.mapDerivedCategoryFactors.inv.app K =
      (DerivedCategory.singleFunctor D 0).map c.inv ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map i.inv) := by
  let a := F.mapDerivedCategoryFactors.app K ≪≫ DerivedCategory.Q.mapIso u ≪≫
    DerivedCategory.Q.mapIso j
  let b := F.mapDerivedCategory.mapIso (DerivedCategory.Q.mapIso i) ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app A ≪≫ (DerivedCategory.singleFunctor D 0).mapIso c
  have hab : a = b := Iso.ext (derivedSingle_normalization F i j u.hom c.hom h)
  simpa only [a, b, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] using
    congrArg Iso.inv hab

end HodgeLean.Foundations.Motives
