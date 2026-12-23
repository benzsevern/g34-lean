module

public import HodgeLean.Foundations.Motives.CorrespondenceEdgeSourceDerived
public import HodgeLean.Foundations.Motives.CorrespondenceEdgeClassDerived
public import HodgeLean.Foundations.Motives.CorrespondenceHomClassDerivedTransport
public import HodgeLean.Foundations.Motives.CorrespondenceShiftedSourceTransport

@[expose] public section

/-! # Inverse image of actual Hom-complex edge classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Taking an actual Hom-complex edge class commutes with exact inverse image. -/
theorem cohomologyClassToHypercohomology_inverseImage {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    {K : CochainComplex (AnalyticAdditiveSheaf Y) ℤ}
    {L : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (c : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (.up ℤ)).obj K ⟶ L)
    (n : ℤ) (x : CochainComplex.HomComplex.CohomologyClass
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint Y))) K n) :
    let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X :=
      TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    let a := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
        (pullbackConstantsIso (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)).inv ≫
      (F.mapCochainComplexSingleFunctor 0).inv.app
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ))
    cohomologyClassToHypercohomology X L n (functorClassTransport F a c n x) =
      hypercohomologyInverseImagePullback f c n (cohomologyClassToHypercohomology Y K n x) := by
  let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X :=
    TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  let a := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
      (pullbackConstantsIso (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)).inv ≫
    (F.mapCochainComplexSingleFunctor 0).inv.app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ))
  let z := Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y) DerivedCategory.Q
    x.toSmallShiftedHom.{1}
  let s := DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
    F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)
  let t := F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map c
  have hl := (cohomologyClassToHypercohomology_derived X L n (functorClassTransport F a c n x)).trans
    (congrArg (fun v => DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).hom ≫ v)
      (functorClassTransport_derivedHom F a c n x))
  have hs := congrArg (fun v => v ≫ z.map F.mapDerivedCategory ≫ t⟦n⟧')
    (integerEdgeSource_derived_normalization f)
  have hmy := (congrArg (fun v : ShiftedHom
      (DerivedCategory.Q.obj (constantIntegerSheafComplexInt Y)) (DerivedCategory.Q.obj K) n =>
        v.map F.mapDerivedCategory)
      (cohomologyClassToHypercohomology_derived Y K n x)).trans
    (shiftedHom_map_precomp F.mapDerivedCategory n
      (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle Y).hom) z)
  have hr := (hypercohomologyInverseImagePullback_derived f c n
    (cohomologyClassToHypercohomology Y K n x)).trans
    (congrArg (fun v => s ≫ v ≫ t⟦n⟧') hmy)
  apply (hypercohomologyDerivedEquiv X L n).injective
  dsimp only [s, t, z, F, a] at hl hs hr
  simp only [Category.assoc] at hl hs hr
  exact hl.trans (hs.trans hr.symm)

end HodgeLean.Foundations.Motives
