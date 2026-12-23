module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFiltration
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPullbackConstants

@[expose] public section

/-! # Naturality of the de Rham constant augmentation
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
/-- Sheafified holomorphic pullback preserves the augmentation by complex constants. -/
theorem holomorphicDeRhamSheafPullback_constants {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) :
    constantsToHolomorphicDeRhamZeroSheaf Y e ≫ holomorphicDeRhamSheafPullback d e f 0 =
      TopCat.Sheaf.constantRestriction (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℂ) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
          (constantsToHolomorphicDeRhamZeroSheaf X d) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) _ _
    ((TopCat.Sheaf.pushforward AddCommGrpCat q).obj (holomorphicDeRhamSheaf X d 0)).property
  change toSheafify _ _ ≫
      (sheafifyMap (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
        (constantsToHolomorphicDeRhamZero Y e) ≫
          (holomorphicDeRhamSheafPullback d e f 0).hom) =
    toSheafify _ _ ≫ ((TopCat.Sheaf.constantRestriction q (AddCommGrpCat.of ℂ)).hom ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat q).map
        (sheafifyMap (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          (constantsToHolomorphicDeRhamZero X d)))
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    holomorphicDeRhamSheafPullback_unit, ← Category.assoc,
    holomorphicDeRhamPresheafPullback_constants,
    ← (TopCat.Presheaf.pushforward AddCommGrpCat q).map_comp,
    toSheafify_naturality]
  rw [← Category.assoc, TopCat.Sheaf.toSheafify_constantRestriction]
  rfl

/-- Pullback on nonnegative de Rham complexes preserves the constant augmentation. -/
theorem holomorphicDeRhamComplexPullback_constants {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) :
    constantsToHolomorphicDeRhamComplex Y e ≫ holomorphicDeRhamComplexPullback d e f =
      (CochainComplex.single₀ (AnalyticAdditiveSheaf Y)).map
        (TopCat.Sheaf.constantRestriction (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℂ)) ≫
      (HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f)))
        (ComplexShape.up ℕ) 0).inv.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℂ)) ≫
      ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (constantsToHolomorphicDeRhamComplex X d) := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change constantsToHolomorphicDeRhamZeroSheaf Y e ≫ holomorphicDeRhamSheafPullback d e f 0 = _
  exact holomorphicDeRhamSheafPullback_constants d e f

end HodgeLean.Foundations.Motives
