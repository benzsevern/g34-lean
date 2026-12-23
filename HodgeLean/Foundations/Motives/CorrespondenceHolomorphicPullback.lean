module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.Adapters.ExpHolomorphic

@[expose] public section

/-! # Holomorphic functions under morphism pullback
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped ContDiff Manifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Composition with a scheme morphism on each inverse-image analytic open. -/
def holomorphicFunctionPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) :
    OpenHolomorphicFunctions Y e U →ₐ[ℂ]
      OpenHolomorphicFunctions X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) where
  toFun g := ⟨g.1 ∘ Set.restrictPreimage _ (Point.map f), by
    change ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω _
    apply ContMDiff.comp (I' := 𝓘(ℂ, Fin e → ℂ)) g.2
    intro x
    apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ x).mp
    exact ((spec_contMDiff_pointMap X Y d e f).comp contMDiff_subtype_val) x⟩
  map_one' := by apply Subtype.ext; funext x; rfl
  map_mul' g h := by apply Subtype.ext; funext x; rfl
  map_zero' := by apply Subtype.ext; funext x; rfl
  map_add' g h := by apply Subtype.ext; funext x; rfl
  commutes' z := by apply Subtype.ext; funext x; rfl

/-- Pulling functions back commutes with restriction to a smaller analytic open. -/
theorem holomorphicFunctionPullback_restriction {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) {U V : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ} (i : U ⟶ V) :
    (holomorphicRestrictionAlgHom X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.map i)).comp
        (holomorphicFunctionPullback d e f U) =
    (holomorphicFunctionPullback d e f V).comp (holomorphicRestrictionAlgHom Y e i) := by
  apply AlgHom.ext
  intro g
  apply Subtype.ext
  rfl

end HodgeLean.Foundations.Motives
