module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProduct
public import HodgeLean.Foundations.Motives.CorrespondenceFormProductMap

@[expose] public section

/-! # Restriction of actual holomorphic products
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The quotient product is represented by the literal algebraic form product. -/
theorem holomorphicFormProduct_mk (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p q : ℕ)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p)
    (b : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) q) :
    holomorphicFormProduct X d U p q (Submodule.Quotient.mk a)
      (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk
          (deRhamFormProduct (OpenHolomorphicFunctions X d U) p q a b) := rfl

/-- Restriction preserves multiplication of actual holomorphic forms. -/
theorem holomorphicFormProduct_restriction (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    {U V : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ} (i : U ⟶ V)
    (p q : ℕ) (a : HolomorphicForm X d U p) (b : HolomorphicForm X d U q) :
    holomorphicFormRestriction X d i (p + q) (holomorphicFormProduct X d U p q a b) =
      holomorphicFormProduct X d V p q (holomorphicFormRestriction X d i p a)
        (holomorphicFormRestriction X d i q b) := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (chartEvaluationKernel X d U p) a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (chartEvaluationKernel X d U q) b
  exact congrArg (chartEvaluationKernel X d V (p + q)).mkQ
    (deRhamFormProduct_map (holomorphicRestrictionAlgHom X d i) p q a b)

end HodgeLean.Foundations.Motives
