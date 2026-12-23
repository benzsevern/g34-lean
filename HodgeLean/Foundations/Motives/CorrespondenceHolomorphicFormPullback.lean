module

public import HodgeLean.Foundations.Motives.CorrespondenceFormPullback

@[expose] public section

/-! # Pullback on holomorphic differential forms
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped ContDiff Manifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Pullback descends to the quotient defining actual holomorphic forms. -/
def holomorphicFormPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) (p : ℕ) :
    HolomorphicForm Y e U p →ₗ[ℂ]
      HolomorphicForm X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) p :=
  (chartEvaluationKernel Y e U p).liftQ
    ((chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) p).mkQ.comp
        (formPullback d e f U p)) (by
      intro θ hθ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact formPullback_mem_chartEvaluationKernel d e f U p hθ)

/-- Pullback of holomorphic forms commutes with exterior differentiation. -/
theorem holomorphicFormPullback_differential {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) (p : ℕ)
    (θ : HolomorphicForm Y e U p) :
    holomorphicFormPullback d e f U (p + 1)
      (holomorphicFormDifferential Y e U p θ) =
    holomorphicFormDifferential X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) p
      (holomorphicFormPullback d e f U p θ) := by
  obtain ⟨θ, rfl⟩ := Submodule.mkQ_surjective (chartEvaluationKernel Y e U p) θ
  change (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) (p + 1)).mkQ
      (Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f U) (p + 1)
        (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions Y e U) p θ)) =
    (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) (p + 1)).mkQ
      (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)) p
          (Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f U) p θ))
  exact congrArg _ (Algebra.DeRham.map_differential ℂ
    (holomorphicFunctionPullback d e f U) p θ)

/-- Pullback of holomorphic forms commutes with restriction to smaller opens. -/
theorem holomorphicFormPullback_restriction {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) {U V : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ} (i : U ⟶ V)
    (p : ℕ) (θ : HolomorphicForm Y e U p) :
    holomorphicFormRestriction X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.map i) p
      (holomorphicFormPullback d e f U p θ) =
    holomorphicFormPullback d e f V p (holomorphicFormRestriction Y e i p θ) := by
  obtain ⟨θ, rfl⟩ := Submodule.mkQ_surjective (chartEvaluationKernel Y e U p) θ
  change (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj V) p).mkQ
      ((Algebra.DeRham.map ℂ (holomorphicRestrictionAlgHom X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.map i)) p)
        (Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f U) p θ)) =
    (chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj V) p).mkQ
      ((Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f V) p)
        (Algebra.DeRham.map ℂ (holomorphicRestrictionAlgHom Y e i) p θ))
  have h := congrArg (fun α => Algebra.DeRham.map ℂ α p)
    (holomorphicFunctionPullback_restriction d e f i)
  rw [Algebra.DeRham.map_comp, Algebra.DeRham.map_comp] at h
  exact congrArg _ (LinearMap.congr_fun h θ)

end HodgeLean.Foundations.Motives
