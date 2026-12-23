module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerDerivedSource
public import HodgeLean.Foundations.Motives.CorrespondenceFieldDerivedTarget
public import HodgeLean.Foundations.Motives.CorrespondenceShiftedComparisonSquare

@[expose] public section

/-! # Normalization of the actual inverse-image derived morphism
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
/-- The actual hypercohomology inverse image respects its source and coefficient normalizations in the derived category. -/
theorem constantInverseImage_derived_normalization {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    (n : ℕ) (α : ℍ^(n : ℤ)(Y; constantFieldSheafComplexInt ℚ Y)) :
    let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift X).inv ≫
        hypercohomologyDerivedEquiv X (constantFieldSheafComplexInt ℚ X) (n : ℤ)
          (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) (n : ℤ) α) ≫
        (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle ℚ X).hom)⟦(n : ℤ)⟧' =
      ((DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
            (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of (ULift ℤ))).inv ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ)))) ≫
      ShiftedHom.map (X := DerivedCategory.Q.obj ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf Y) 0).obj
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ)))))
        (Y := DerivedCategory.Q.obj ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf Y) 0).obj
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℚ))))
        (a := (n : ℤ))
        (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift Y).inv ≫
          hypercohomologyDerivedEquiv Y (constantFieldSheafComplexInt ℚ Y) (n : ℤ) α ≫
          (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle ℚ Y).hom)⟦(n : ℤ)⟧')
        F.mapDerivedCategory ≫
      ((F.mapDerivedCategorySingleFunctor 0).hom.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℚ)) ≫
        (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
            (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℚ)).hom)⟦(n : ℤ)⟧' := by
  let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  let IY := constantIntegerSheafComplexIntIsoSingleULift Y
  let IX := constantIntegerSheafComplexIntIsoSingleULift X
  let JY := constantFieldSheafComplexIntIsoSingle ℚ Y
  let JX := constantFieldSheafComplexIntIsoSingle ℚ X
  let b := hypercohomologyDerivedEquiv Y (constantFieldSheafComplexInt ℚ Y) (n : ℤ) α
  let s := DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
    F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)
  let t := F.mapDerivedCategoryFactors.hom.app (constantFieldSheafComplexInt ℚ Y) ≫
    DerivedCategory.Q.map (constantFieldInverseImagePullback ℚ f)
  let s' := (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
        (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of (ULift ℤ))).inv ≫
    (F.mapDerivedCategorySingleFunctor 0).inv.app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ)))
  let t' := (F.mapDerivedCategorySingleFunctor 0).hom.app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℚ)) ≫
    (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
        (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℚ)).hom
  have hs : DerivedCategory.Q.map IX.inv ≫ s =
      s' ≫ F.mapDerivedCategory.map (DerivedCategory.Q.map IY.inv) := by
    dsimp only [s, s', IX, IY, F]
    simpa only [Category.assoc] using inverseImageIntegerComplexIso_derived_source f
  have ht : t ≫ DerivedCategory.Q.map JX.hom =
      F.mapDerivedCategory.map (DerivedCategory.Q.map JY.hom) ≫ t' := by
    dsimp only [t, t', JX, JY, F]
    simpa only [Category.assoc] using constantFieldInverseImagePullback_derived_target ℚ f
  have hsq := shiftedHom_normalization_square F.mapDerivedCategory (n : ℤ) b
    (DerivedCategory.Q.map IY.inv) (DerivedCategory.Q.map JY.hom)
    (DerivedCategory.Q.map IX.inv) s t (DerivedCategory.Q.map JX.hom) s' t' hs ht
  have hl := congrArg (fun v => DerivedCategory.Q.map IX.inv ≫ v ≫
      (DerivedCategory.Q.map JX.hom)⟦(n : ℤ)⟧')
    (hypercohomologyInverseImagePullback_derived f (constantFieldInverseImagePullback ℚ f) (n : ℤ) α)
  dsimp only [s, t, b, s', t', IX, IY, JX, JY] at hsq
  dsimp only [F] at hsq
  dsimp only [IX, JX] at hl
  simp only [Category.assoc] at hl hsq
  simpa only [Category.assoc] using hl.trans hsq

end HodgeLean.Foundations.Motives
