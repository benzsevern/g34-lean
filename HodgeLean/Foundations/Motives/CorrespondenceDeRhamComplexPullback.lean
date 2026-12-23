module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafPullback
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import HodgeConjecture.Mathlib.CategoryTheory.ZeroMorphismsCompat

@[expose] public section

/-! # Morphism pullback on holomorphic de Rham complexes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The degreewise holomorphic pullbacks assemble into a map of sheaf complexes. -/
def holomorphicDeRhamComplexPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) :
    holomorphicDeRhamComplex Y e ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplex X d) where
  f p := holomorphicDeRhamSheafPullback d e f p
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst j
    change holomorphicDeRhamSheafPullback d e f i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
          ((holomorphicDeRhamComplex X d).d i (i + 1)) =
      (holomorphicDeRhamComplex Y e).d i (i + 1) ≫
        holomorphicDeRhamSheafPullback d e f (i + 1)
    simp only [holomorphicDeRhamComplex_d]
    exact (holomorphicDeRhamSheafPullback_differential d e f i).symm

/-- The same pullback on the existing integer-indexed holomorphic de Rham complexes. -/
def holomorphicDeRhamComplexIntPullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) :
    Ω•(Y) ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Ω•(X) := by
  exact HomologicalComplex.extendMap
    (holomorphicDeRhamComplexPullback (dim X.left) (dim Y.left) f)
    ComplexShape.embeddingUpNat ≫
    (HomologicalComplex.mapExtendCanonicalIso
      (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f)))
      (holomorphicDeRhamComplex X (dim X.left)) ComplexShape.embeddingUpNat).inv

end HodgeLean.Foundations.Motives
