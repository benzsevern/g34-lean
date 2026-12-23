module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularInverseImage

@[expose] public section

/-! # The actual rational constant augmentation under singular inverse image
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual constant augmentation commutes with inverse image of rational singular-cochain complexes. -/
theorem constantsToSingularComplexInt_inverseImage {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (.up ℤ)).map (constantsToSingularCochainComplexInt Y ℚ) ≫
      singularComplexInverseImagePullback f =
    constantFieldInverseImagePullback ℚ f ≫ constantsToSingularCochainComplexInt X ℚ := by
  let q := TopCat.ofHom (Point.continuousMap f)
  change ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex (.up ℤ)).map
      (constantsToSingularCochainComplexInt Y ℚ) ≫
      sheafComplexPullbackAdjunct q (singularComplexIntPullback f) =
    sheafComplexPullbackAdjunct q (constantSheafComplexPullbackInt q (AddCommGrpCat.of ℚ)) ≫
      constantsToSingularCochainComplexInt X ℚ
  calc
    _ = sheafComplexPullbackAdjunct q
        (constantsToSingularCochainComplexInt Y ℚ ≫ singularComplexIntPullback f) :=
      (sheafComplexPullbackAdjunct_precomp q _ _).symm
    _ = sheafComplexPullbackAdjunct q
        (constantSheafComplexPullbackInt q (AddCommGrpCat.of ℚ) ≫
          ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (.up ℤ)).map
            (constantsToSingularCochainComplexInt X ℚ)) :=
      congrArg (sheafComplexPullbackAdjunct q) (singularComplexIntPullback_constants f)
    _ = _ := sheafComplexPullbackAdjunct_postcomp q _ _

end HodgeLean.Foundations.Motives
