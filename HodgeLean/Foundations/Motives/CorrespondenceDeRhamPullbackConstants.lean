module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafPullback

@[expose] public section

/-! # Constants and holomorphic pullback
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The descended pullback preserves constant holomorphic zero-forms. -/
theorem holomorphicFormPullback_ofConstant {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) (z : ℂ) :
    holomorphicFormPullback d e f U 0 (holomorphicFormOfConstant Y e U z) =
      holomorphicFormOfConstant X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) z := by
  change (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) 0).mkQ
      (Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f U) 0
        (Algebra.DeRham.ofConstant ℂ (OpenHolomorphicFunctions Y e U) z)) =
    (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) 0).mkQ
      (Algebra.DeRham.ofConstant ℂ (OpenHolomorphicFunctions X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)) z)
  exact congrArg _ (Algebra.DeRham.map_ofConstant ℂ (holomorphicFunctionPullback d e f U) z)

/-- Presheaf pullback respects the augmentation by constant functions. -/
theorem holomorphicDeRhamPresheafPullback_constants {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) :
    constantsToHolomorphicDeRhamZero Y e ≫ holomorphicDeRhamPresheafPullback d e f 0 =
      (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).map
        (constantsToHolomorphicDeRhamZero X d) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext z
  exact holomorphicFormPullback_ofConstant d e f U z

end HodgeLean.Foundations.Motives
