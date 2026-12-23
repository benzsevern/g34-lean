module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexNaturality

@[expose] public section

/-! # Coefficient comparison and complex pullback
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual field-to-complex coefficient map commutes with constant complex pullback. -/
theorem fieldToComplexConstantSheafComplexInt_pullback (K : Type) [Field K] [Algebra K ℂ]
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    fieldToComplexConstantSheafComplexInt K Y ≫
        constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℂ) =
      constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (fieldToComplexConstantSheafComplexInt K X) := by
  exact constantSheafComplexPullbackInt_naturality (TopCat.ofHom (Point.continuousMap f))
    (AddCommGrpCat.ofHom (algebraMap K ℂ).toAddMonoidHom)

/-- The actual field-to-de Rham augmentation is natural under holomorphic complex pullback. -/
theorem fieldToHolomorphicDeRhamComplexInt_pullback (K : Type) [Field K] [Algebra K ℂ]
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) :
    fieldToHolomorphicDeRhamComplexInt K Y ≫ holomorphicDeRhamComplexIntPullback f =
      constantSheafComplexPullbackInt (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (fieldToHolomorphicDeRhamComplexInt K X) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  unfold fieldToHolomorphicDeRhamComplexInt
  rw [Category.assoc, holomorphicDeRhamComplexIntPullback_constants f,
    ← Category.assoc, fieldToComplexConstantSheafComplexInt_pullback K f,
    Category.assoc, ← (P.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp]

end HodgeLean.Foundations.Motives
