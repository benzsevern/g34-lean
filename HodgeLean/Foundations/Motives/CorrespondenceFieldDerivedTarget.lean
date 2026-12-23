module

public import HodgeLean.Foundations.Motives.CorrespondenceDerivedSingleNormalization

@[expose] public section

/-! # The derived constant-field target transport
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
/-- The constant-field target transport agrees with the normalized exact-functor target transport. -/
theorem constantFieldInverseImagePullback_derived_target (K : Type) [Field K]
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    F.mapDerivedCategoryFactors.hom.app (constantFieldSheafComplexInt K Y) ≫
        DerivedCategory.Q.map (constantFieldInverseImagePullback K f) ≫
        DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle K X).hom =
      F.mapDerivedCategory.map (DerivedCategory.Q.map (constantFieldSheafComplexIntIsoSingle K Y).hom) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of K)) ≫
        (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
            (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K)).hom := by
  apply derivedSingle_normalization
    (TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f)))
    (constantFieldSheafComplexIntIsoSingle K Y)
    (constantFieldSheafComplexIntIsoSingle K X)
  rw [constantFieldInverseImagePullback_eq_iso]
  exact constantComplexInverseImageIso_single (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K)

end HodgeLean.Foundations.Motives
