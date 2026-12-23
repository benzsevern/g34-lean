module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexAdjunct
public import HodgeLean.Foundations.Motives.SheafPullbackOfHomCompat

@[expose] public section

/-! # Inverse-image maps of filtered de Rham complexes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The inverse-image form of the actual holomorphic de Rham pullback. -/
def deRhamInverseImagePullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Ω•(Y) ⟶ Ω•(X) :=
  sheafComplexPullbackAdjunct (TopCat.ofHom (Point.continuousMap f))
    (holomorphicDeRhamComplexIntPullback f)

/-- The inverse-image form of pullback on the actual form-degree truncations. -/
def filteredDeRhamInverseImagePullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p : ℤ) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (F^p Ω•(Y)) ⟶ F^p Ω•(X) :=
  sheafComplexPullbackAdjunct (TopCat.ofHom (Point.continuousMap f))
    (holomorphicFilteredDeRhamComplexPullback f p)

/-- Inverse-image pullback preserves the inclusions of the Hodge-filtered complexes. -/
theorem filteredDeRhamInverseImagePullback_inclusion {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p : ℤ) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (hodgeFilteredDeRhamInclusion Y p) ≫
        deRhamInverseImagePullback f =
      filteredDeRhamInverseImagePullback f p ≫ hodgeFilteredDeRhamInclusion X p := by
  let q := TopCat.ofHom (Point.continuousMap f)
  change ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (hodgeFilteredDeRhamInclusion Y p) ≫
      sheafComplexPullbackAdjunct q (holomorphicDeRhamComplexIntPullback f) =
    sheafComplexPullbackAdjunct q (holomorphicFilteredDeRhamComplexPullback f p) ≫
      hodgeFilteredDeRhamInclusion X p
  calc
    _ = sheafComplexPullbackAdjunct q
        (hodgeFilteredDeRhamInclusion Y p ≫ holomorphicDeRhamComplexIntPullback f) :=
      (sheafComplexPullbackAdjunct_precomp q _ _).symm
    _ = sheafComplexPullbackAdjunct q
        (holomorphicFilteredDeRhamComplexPullback f p ≫
          ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (hodgeFilteredDeRhamInclusion X p)) :=
      congrArg (sheafComplexPullbackAdjunct q)
        (holomorphicFilteredDeRhamComplexPullback_inclusion f p).symm
    _ = _ := sheafComplexPullbackAdjunct_postcomp q _ _

end HodgeLean.Foundations.Motives
