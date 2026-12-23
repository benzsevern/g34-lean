module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicFormPullback

@[expose] public section

/-! # Pullback on the holomorphic de Rham presheaf complex
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The holomorphic form pullbacks constitute a morphism of analytic presheaves. -/
def holomorphicDeRhamPresheafPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (p : ℕ) :
    holomorphicDeRhamPresheaf Y e p ⟶
      (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).obj
        (holomorphicDeRhamPresheaf X d p) where
  app U := AddCommGrpCat.ofHom (holomorphicFormPullback d e f U p).toAddMonoidHom
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    ext θ
    exact (holomorphicFormPullback_restriction d e f i p θ).symm

/-- The presheaf pullback commutes with the holomorphic de Rham differential. -/
theorem holomorphicDeRhamPresheafPullback_differential {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (p : ℕ) :
    holomorphicDeRhamDifferential Y e p ≫ holomorphicDeRhamPresheafPullback d e f (p + 1) =
      holomorphicDeRhamPresheafPullback d e f p ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
          (holomorphicDeRhamDifferential X d p) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext θ
  exact holomorphicFormPullback_differential d e f U p θ

end HodgeLean.Foundations.Motives
