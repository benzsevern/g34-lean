module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductRestriction

@[expose] public section

/-! # Indexed degrees for actual holomorphic products
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Holomorphic multiplication with its output degree specified by an equality. -/
def holomorphicFormProductOf (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ)
    {p q k : ℕ} (h : p + q = k) :
    HolomorphicForm X d U p →ₗ[ℂ] HolomorphicForm X d U q →ₗ[ℂ]
      HolomorphicForm X d U k :=
  (holomorphicFormProduct X d U p q).compr₂
    { toFun := fun a => h ▸ a
      map_add' := by subst k; intros; rfl
      map_smul' := by subst k; intros; rfl }

/-- On representatives, the indexed product is still literal exterior multiplication. -/
theorem holomorphicFormProductOf_mk (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ)
    {p q k : ℕ} (h : p + q = k)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p)
    (b : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) q) :
    holomorphicFormProductOf X d U h (Submodule.Quotient.mk a)
      (Submodule.Quotient.mk b) =
    Submodule.Quotient.mk
      ⟨(a : Algebra.DeRham.ExtAlg ℂ (OpenHolomorphicFunctions X d U)) * b,
        h ▸ deRhamForm_mul_mem a b⟩ := by
  subst k
  rfl

end HodgeLean.Foundations.Motives
