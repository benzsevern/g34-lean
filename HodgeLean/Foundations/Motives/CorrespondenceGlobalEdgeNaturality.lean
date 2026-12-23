module

public import HodgeLean.Foundations.Motives.CorrespondenceEdgeClassNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerHomComplexPullback

@[expose] public section

/-! # Naturality of the actual global-section hypercohomology edge map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CochainComplex CochainComplex.HomComplex
open HodgeLean.Foundations HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual edge map from global-section cohomology to hypercohomology commutes with inverse image. -/
theorem globalSectionsToHypercohomology_inverseImage {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    {K : CochainComplex (AnalyticAdditiveSheaf Y) ℤ}
    {L : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (c : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (.up ℤ)).obj K ⟶ L)
    (n : ℤ) (x : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint Y)) K).homology n) :
    globalSectionsToHypercohomology X L n
      (HomologicalComplex.homologyMap
        (globalInverseImageComplexUnit (TopCat.ofHom (Point.continuousMap f)) K ≫
          ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
            (TopCat.of (ComplexPoint X))).mapHomologicalComplex (.up ℤ)).map c) n x) =
      hypercohomologyInverseImagePullback f c n (globalSectionsToHypercohomology Y K n x) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  let F : AnalyticAdditiveSheaf Y ⥤ AnalyticAdditiveSheaf X := TopCat.Sheaf.pullback AddCommGrpCat q
  let a := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
      (pullbackConstantsIso q (AddCommGrpCat.of ℤ)).inv ≫
    (F.mapCochainComplexSingleFunctor 0).inv.app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ))
  let T := functorHomTransport F a c
  let G := globalInverseImageComplexUnit q K ≫
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of (ComplexPoint X))).mapHomologicalComplex (.up ℤ)).map c
  have hn : (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
      (TopCat.of (ComplexPoint Y)) K).inv ≫ T = G ≫
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) L).inv := by
    rw [Iso.inv_comp_eq]
    dsimp only [G]
    rw [← Category.assoc, ← integerGeneratorHomComplex_transport q K L c,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hp : HomologicalComplex.homologyMap
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) L).inv n
        (HomologicalComplex.homologyMap G n x) =
      HomologicalComplex.homologyMap T n
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint Y)) K).inv n x) := by
    have h := congrArg (fun k => HomologicalComplex.homologyMap k n) hn
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact (ConcreteCategory.congr_hom h x).symm
  change cohomologyClassToHypercohomology X L n
    (homologyAddEquiv _ L n (HomologicalComplex.homologyMap
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) L).inv n
        (HomologicalComplex.homologyMap G n x))) =
    hypercohomologyInverseImagePullback f c n (cohomologyClassToHypercohomology Y K n
      (homologyAddEquiv _ K n (HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint Y)) K).inv n x)))
  rw [hp]
  have ht := homologyAddEquiv_functorHomTransport F a c n
    (HomologicalComplex.homologyMap
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint Y)) K).inv n x)
  exact (congrArg (cohomologyClassToHypercohomology X L n) ht).trans
    (cohomologyClassToHypercohomology_inverseImage f c n _)

end HodgeLean.Foundations.Motives
