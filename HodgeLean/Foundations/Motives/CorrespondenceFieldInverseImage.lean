module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldComplexPullback

@[expose] public section

/-! # Field augmentations under sheaf inverse image
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The inverse-image adjunct of actual constant field complex restriction. -/
def constantFieldInverseImagePullback (K : Type) [Field K]
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (constantFieldSheafComplexInt K Y) ⟶
        constantFieldSheafComplexInt K X :=
  sheafComplexPullbackAdjunct (TopCat.ofHom (Point.continuousMap f))
    (constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K))

/-- The actual field-to-de Rham augmentation commutes with inverse-image pullback. -/
theorem fieldToHolomorphicDeRhamComplexInt_inverseImage (K : Type) [Field K] [Algebra K ℂ]
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (fieldToHolomorphicDeRhamComplexInt K Y) ≫
        deRhamInverseImagePullback f =
      constantFieldInverseImagePullback K f ≫ fieldToHolomorphicDeRhamComplexInt K X := by
  let q := TopCat.ofHom (Point.continuousMap f)
  change ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (fieldToHolomorphicDeRhamComplexInt K Y) ≫
      sheafComplexPullbackAdjunct q (holomorphicDeRhamComplexIntPullback f) =
    sheafComplexPullbackAdjunct q
      (constantSheafComplexPullbackInt q (AddCommGrpCat.of K)) ≫
        fieldToHolomorphicDeRhamComplexInt K X
  calc
    _ = sheafComplexPullbackAdjunct q
        (fieldToHolomorphicDeRhamComplexInt K Y ≫ holomorphicDeRhamComplexIntPullback f) :=
      (sheafComplexPullbackAdjunct_precomp q _ _).symm
    _ = sheafComplexPullbackAdjunct q
        (constantSheafComplexPullbackInt q (AddCommGrpCat.of K) ≫
          ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (fieldToHolomorphicDeRhamComplexInt K X)) :=
      congrArg (sheafComplexPullbackAdjunct q) (fieldToHolomorphicDeRhamComplexInt_pullback K f)
    _ = _ := sheafComplexPullbackAdjunct_postcomp q _ _

/-- The field augmentation square induces the literal hypercohomology square. -/
theorem hypercohomologyFieldToDeRham_naturality (K : Type) [Field K] [Algebra K ℂ]
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (n : ℤ) (α : ℍ^n(Y; constantFieldSheafComplexInt K Y)) :
    hypercohomologyInverseImagePullback f (deRhamInverseImagePullback f) n
        (hypercohomologyMap Y (fieldToHolomorphicDeRhamComplexInt K Y) n α) =
      hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt K X) n
        (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback K f) n α) :=
  hypercohomologyInverseImagePullback_naturality f
    (fieldToHolomorphicDeRhamComplexInt K Y) (fieldToHolomorphicDeRhamComplexInt K X)
    (constantFieldInverseImagePullback K f) (deRhamInverseImagePullback f)
    (fieldToHolomorphicDeRhamComplexInt_inverseImage K f) n α

end HodgeLean.Foundations.Motives
