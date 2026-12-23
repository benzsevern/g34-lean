module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafPullback

@[expose] public section

/-! # Pullback on the holomorphic de Rham sheaves
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Sheafification extends the actual pullback of holomorphic forms. -/
def holomorphicDeRhamSheafPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (p : ℕ) :
    holomorphicDeRhamSheaf Y e p ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).obj
        (holomorphicDeRhamSheaf X d p) :=
  ⟨sheafifyLift (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
    (holomorphicDeRhamPresheafPullback d e f p ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
        (toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          (holomorphicDeRhamPresheaf X d p)))
    ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).obj
      (holomorphicDeRhamSheaf X d p)).property⟩

/-- The sheaf pullback agrees with pullback before sheafification. -/
@[reassoc]
theorem holomorphicDeRhamSheafPullback_unit {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (p : ℕ) :
    toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
        (holomorphicDeRhamPresheaf Y e p) ≫
      (holomorphicDeRhamSheafPullback d e f p).hom =
    holomorphicDeRhamPresheafPullback d e f p ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
        (toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          (holomorphicDeRhamPresheaf X d p)) :=
  toSheafify_sheafifyLift _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf pullback commutes with exterior differentiation. -/
theorem holomorphicDeRhamSheafPullback_differential {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (p : ℕ) :
    holomorphicDeRhamSheafDifferential Y e p ≫
        holomorphicDeRhamSheafPullback d e f (p + 1) =
      holomorphicDeRhamSheafPullback d e f p ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
          (holomorphicDeRhamSheafDifferential X d p) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) _ _
    ((TopCat.Sheaf.pushforward AddCommGrpCat q).obj
      (holomorphicDeRhamSheaf X d (p + 1))).property
  change toSheafify _ _ ≫
      (sheafifyMap (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
        (holomorphicDeRhamDifferential Y e p) ≫
          (holomorphicDeRhamSheafPullback d e f (p + 1)).hom) =
    toSheafify _ _ ≫ ((holomorphicDeRhamSheafPullback d e f p).hom ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat q).map
        (sheafifyMap (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          (holomorphicDeRhamDifferential X d p)))
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    holomorphicDeRhamSheafPullback_unit, ← Category.assoc,
    holomorphicDeRhamPresheafPullback_differential, Category.assoc,
    ← (TopCat.Presheaf.pushforward AddCommGrpCat q).map_comp,
    toSheafify_naturality, (TopCat.Presheaf.pushforward AddCommGrpCat q).map_comp,
    ← Category.assoc, ← holomorphicDeRhamSheafPullback_unit, Category.assoc]

end HodgeLean.Foundations.Motives
