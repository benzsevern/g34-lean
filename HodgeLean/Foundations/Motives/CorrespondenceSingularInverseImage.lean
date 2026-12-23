module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularAugmentationInt
public import HodgeLean.Foundations.Motives.CorrespondenceFieldInverseImage

@[expose] public section

/-! # The actual inverse-image map on rational singular-cochain complexes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The inverse-image adjunct of the actual integer-indexed rational singular-cochain pullback. -/
def singularComplexInverseImagePullback {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (.up ℤ)).obj (singularCochainSheafComplexInt Y ℚ) ⟶ singularCochainSheafComplexInt X ℚ :=
  sheafComplexPullbackAdjunct (TopCat.ofHom (Point.continuousMap f)) (singularComplexIntPullback f)

end HodgeLean.Foundations.Motives
