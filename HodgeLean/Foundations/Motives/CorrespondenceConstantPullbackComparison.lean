module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantDerivedNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceSheafPullbackDerived

@[expose] public section

/-! # Comparing the actual constant-complex and sheaf-cohomology pullbacks
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory
local instance constantPullbackSiteDerived (X : Over (Spec ↧ℂ)) :
    HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat) :=
  analyticHasDerivedCategory X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual inverse-image construction on rational constant complexes induces the canonical sheaf-cohomology pullback. -/
theorem constantInverseImage_eq_sheafPullback {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    (n : ℕ) (α : ℍ^(n : ℤ)(Y; constantFieldSheafComplexInt ℚ Y)) :
    hypercohomologyAddEquivConstantCohomology ℚ X n
        (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) (n : ℤ) α) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback
        (TopCat.ofHom (Point.continuousMap f)) n
        (hypercohomologyAddEquivConstantCohomology ℚ Y n α) := by
  let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X :=
    TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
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
  have hl := constantCohomologyComparison_hom ℚ X n
    (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) (n : ℤ) α)
  have hd := constantInverseImage_derived_normalization f n α
  have hm := congrArg (fun v : ShiftedHom
      ((DerivedCategory.singleFunctor (AnalyticAdditiveSheaf Y) 0).obj
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ))))
      ((DerivedCategory.singleFunctor (AnalyticAdditiveSheaf Y) 0).obj
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℚ))) (n : ℤ) =>
    s' ≫ v.map F.mapDerivedCategory ≫ t'⟦(n : ℤ)⟧')
    (constantCohomologyComparison_hom ℚ Y n α)
  have hr := sheafPullback_hom (TopCat.ofHom (Point.continuousMap f)) n
    (hypercohomologyAddEquivConstantCohomology ℚ Y n α)
  apply Abelian.Ext.ext
  dsimp only [s', t', F] at hm
  simp only [Category.assoc, Functor.map_comp] at hd hm hr
  exact hl.trans (hd.trans (hm.symm.trans hr.symm))

end HodgeLean.Foundations.Motives
