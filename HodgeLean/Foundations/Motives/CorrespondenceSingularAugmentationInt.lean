module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComplexPullback

@[expose] public section

/-! # The integer-indexed singular-cochain augmentation square
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual rational constant augmentation commutes with integer-indexed singular-cochain pullback. -/
theorem singularComplexIntPullback_constants {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    constantsToSingularCochainComplexInt Y ℚ ≫ singularComplexIntPullback f =
      constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℚ) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (.up ℤ)).map (constantsToSingularCochainComplexInt X ℚ) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  have h := extendMappedComplexHom_naturality P ComplexShape.embeddingUpNat
    (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint Y)))
    (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X)))
    (constantSheafComplexPullbackNat q (AddCommGrpCat.of ℚ))
    (HodgeLean.Foundations.Program.singularCochainSheafComplexPullback ℚ q)
    (by simpa only [constantSheafComplexPullbackNat, Category.assoc] using
      HodgeLean.Topology.RationalSheafComparison.singularPullback_augmentation q)
  exact h

end HodgeLean.Foundations.Motives
