module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexPullback

@[expose] public section

/-! # Integer-indexed constant augmentation and de Rham pullback
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Integer-indexed holomorphic de Rham pullback respects the actual constant augmentation. -/
theorem holomorphicDeRhamComplexIntPullback_constants {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) :
    constantsToHolomorphicDeRhamComplexInt Y ≫ holomorphicDeRhamComplexIntPullback f =
      constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℂ) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (constantsToHolomorphicDeRhamComplexInt X) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  have h := extendMappedComplexHom_naturality P ComplexShape.embeddingUpNat
    (constantsToHolomorphicDeRhamComplex Y (dim Y.left))
    (constantsToHolomorphicDeRhamComplex X (dim X.left))
    (constantSheafComplexPullbackNat q (AddCommGrpCat.of ℂ))
    (holomorphicDeRhamComplexPullback (dim X.left) (dim Y.left) f)
    (by simpa only [constantSheafComplexPullbackNat, Category.assoc] using
      holomorphicDeRhamComplexPullback_constants (dim X.left) (dim Y.left) f)
  exact h

end HodgeLean.Foundations.Motives
