module

public import HodgeLean.Foundations.Motives.CorrespondenceTruncationMap

@[expose] public section

/-! # Pullback of the form-degree filtration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Pullback on the existing filtered holomorphic de Rham subcomplexes. -/
def holomorphicFilteredDeRhamComplexPullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p : ℤ) :
    F^p Ω•(Y) ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (F^p Ω•(X)) := by
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat
      (TopCat.ofHom (Point.continuousMap f))).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact HomologicalComplex.stupidTruncMap (holomorphicDeRhamComplexIntPullback f)
      (ComplexShape.embeddingUpIntGE p) ≫
    (mapStupidTruncCanonicalIso
      (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f)))
      Ω•(X) (ComplexShape.embeddingUpIntGE p)).inv

/-- Filtered pullback preserves the literal inclusions defining the Hodge filtration. -/
theorem holomorphicFilteredDeRhamComplexPullback_inclusion {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p : ℤ) :
    holomorphicFilteredDeRhamComplexPullback f p ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (hodgeFilteredDeRhamInclusion X p) =
      hodgeFilteredDeRhamInclusion Y p ≫ holomorphicDeRhamComplexIntPullback f := by
  let F := TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  letI : F.Additive := Functor.additive_of_preserves_binary_products _
  have hi := mapStupidTruncCanonicalIso_inclusion F Ω•(X) (ComplexShape.embeddingUpIntGE p)
  unfold holomorphicFilteredDeRhamComplexPullback
  change (HomologicalComplex.stupidTruncMap (holomorphicDeRhamComplexIntPullback f)
      (ComplexShape.embeddingUpIntGE p) ≫
      (mapStupidTruncCanonicalIso F Ω•(X) (ComplexShape.embeddingUpIntGE p)).inv) ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.stupidTruncInclusion Ω•(X) (ComplexShape.embeddingUpIntGE p)) = _
  rw [Category.assoc, hi, Iso.inv_hom_id_assoc]
  exact HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion
    (ComplexShape.embeddingUpIntGE p) (holomorphicDeRhamComplexIntPullback f)

end HodgeLean.Foundations.Motives
