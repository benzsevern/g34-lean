module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductDegree
public import HodgeLean.Foundations.Motives.CorrespondenceFormProductDerivative

@[expose] public section

/-! # The differential of actual holomorphic products
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

attribute [local instance] chartFieldModule chartFieldTower

/-- Exterior differentiation on representatives is the original algebraic differential. -/
theorem holomorphicFormDifferential_mk (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p : ℕ)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p) :
    holomorphicFormDifferential X d U p (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk
        (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions X d U) p a) := rfl

attribute [local irreducible] holomorphicFormProduct holomorphicFormProductOf

/-- Exterior differentiation obeys the signed product rule on the actual holomorphic quotient. -/
theorem holomorphicFormProduct_differential (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p q : ℕ)
    (a : HolomorphicForm X d U p) (b : HolomorphicForm X d U q) :
    holomorphicFormDifferential X d U (p + q) (holomorphicFormProduct X d U p q a b) =
      ((-1 : ℤˣ) ^ p) • holomorphicFormProductOf X d U (p := p) (q := q + 1) (k := p + q + 1) (by omega : p + (q + 1) = p + q + 1)
        a (holomorphicFormDifferential X d U q b) +
      holomorphicFormProductOf X d U (p := p + 1) (q := q) (k := p + q + 1) (by omega : (p + 1) + q = p + q + 1)
        (holomorphicFormDifferential X d U p a) b := by
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      rw [holomorphicFormProduct_mk, holomorphicFormDifferential_mk]
      rw [holomorphicFormDifferential_mk, holomorphicFormDifferential_mk]
      conv_rhs =>
        arg 1
        arg 2
        rw [holomorphicFormProductOf_mk]
      conv_rhs =>
        arg 2
        rw [holomorphicFormProductOf_mk]
      rw [Units.smul_def, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      apply congrArg (chartEvaluationKernel X d U (p + q + 1)).mkQ
      apply Subtype.ext
      simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, AddSubgroupClass.coe_zsmul, SetLike.val_smul, Algebra.DeRham.coe_differential,
        Units.smul_def] using (deRhamFormProduct_extDeriv a b)

end HodgeLean.Foundations.Motives
