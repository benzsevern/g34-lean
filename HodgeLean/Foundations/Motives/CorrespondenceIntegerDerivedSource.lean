module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerSourceNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceDerivedSingleInverseNormalization

@[expose] public section

/-! # The derived lifted-integer source transport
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
/-- The hypercohomology source transport agrees with the normalized exact-functor source transport. -/
theorem inverseImageIntegerComplexIso_derived_source {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift X).inv ≫
        DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
        F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y) =
      (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
            (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of (ULift ℤ))).inv ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ))) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingleULift Y).inv) := by
  exact derivedSingle_inverse_normalization
    (TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f)))
    (constantIntegerSheafComplexIntIsoSingleULift Y)
    (constantIntegerSheafComplexIntIsoSingleULift X)
    (inverseImageIntegerComplexIso f)
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
      (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of (ULift ℤ)))
    (inverseImageIntegerComplexIso_singleULift f)

end HodgeLean.Foundations.Motives
