module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantSourceNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyPullback

@[expose] public section

/-! # The actual integer source of the hypercohomology edge map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The literal single-integer source of the edge map has the same derived inverse-image normalization. -/
theorem integerEdgeSource_derived_normalization {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X :=
      TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    let a := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
          (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)).inv ≫
      (F.mapCochainComplexSingleFunctor 0).inv.app
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ))
    DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).hom ≫
        DerivedCategory.Q.map a ≫
        F.mapDerivedCategoryFactors.inv.app (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint Y))) =
      (DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
        F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle Y).hom) := by
  let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X :=
    TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  let a := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
        (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)).inv ≫
    (F.mapCochainComplexSingleFunctor 0).inv.app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ))
  have hn : (constantIntegerSheafComplexIntIsoSingle X).hom ≫ a =
      (inverseImageIntegerComplexIso f).inv ≫
        (F.mapHomologicalComplex (.up ℤ)).map (constantIntegerSheafComplexIntIsoSingle Y).hom := by
    rw [inverseImageIntegerComplexIso_eq]
    exact constantComplexInverseImageIso_single_source (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)
  have hq := congrArg DerivedCategory.Q.map hn
  simp only [Functor.map_comp] at hq
  have hf := F.mapDerivedCategoryFactors.inv.naturality (constantIntegerSheafComplexIntIsoSingle Y).hom
  change DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map
      (constantIntegerSheafComplexIntIsoSingle Y).hom) ≫
      F.mapDerivedCategoryFactors.inv.app (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint Y))) =
    F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y) ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle Y).hom) at hf
  calc
    _ = (DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map
          (constantIntegerSheafComplexIntIsoSingle Y).hom)) ≫
        F.mapDerivedCategoryFactors.inv.app (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint Y))) := by
      rw [← Category.assoc, hq]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun k => DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫ k) hf

end HodgeLean.Foundations.Motives
