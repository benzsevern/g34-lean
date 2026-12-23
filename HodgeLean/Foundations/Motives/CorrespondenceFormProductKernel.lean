module

public import HodgeLean.Foundations.Motives.CorrespondenceFormProductEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceFormProductComm

@[expose] public section

/-! # The actual coordinate relations under form multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- Multiplication by an algebraic form preserves the actual coordinate-zero relations in its second factor. -/
theorem formProduct_mem_chartEvaluationKernel_right (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p q : ℕ)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p)
    (b : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) q)
    (hb : b ∈ chartEvaluationKernel X d U q) :
    deRhamFormProduct (OpenHolomorphicFunctions X d U) p q a b ∈
      chartEvaluationKernel X d U (p + q) := by
  refine (mem_chartEvaluationKernel_iff X d U (p + q) _).2 ?_
  intro z y hy
  change extendByZero X d U z
    (chartEvaluationHolo X d U z (p + q)
      (deRhamFormProduct (OpenHolomorphicFunctions X d U) p q a b)) y = 0
  rw [extendByZero_apply_of_mem X d U z _ hy]
  apply chartEvaluationHolo_formProduct_zero_right X d U z ⟨y, hy⟩ p q a b
  have hb0 := (mem_chartEvaluationKernel_iff X d U q b).1 hb z y hy
  change extendByZero X d U z (chartEvaluationHolo X d U z q b) y = 0 at hb0
  rw [extendByZero_apply_of_mem X d U z _ hy] at hb0
  exact hb0

/-- Multiplication preserves the actual coordinate-zero relations in its first factor. -/
theorem formProduct_mem_chartEvaluationKernel_left (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p q : ℕ)
    (a : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) p)
    (b : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) q)
    (ha : a ∈ chartEvaluationKernel X d U p) :
    deRhamFormProduct (OpenHolomorphicFunctions X d U) p q a b ∈
      chartEvaluationKernel X d U (p + q) := by
  let A := OpenHolomorphicFunctions X d U
  have hright := formProduct_mem_chartEvaluationKernel_right X d U q p b a ha
  have htransport : ∀ (k : ℕ) (h : q + p = k),
      (⟨(b : Algebra.DeRham.ExtAlg ℂ A) * a, h ▸ deRhamForm_mul_mem b a⟩ :
        Algebra.DeRham.Form ℂ A k) ∈ chartEvaluationKernel X d U k := by
    intro k h
    subst k
    exact hright
  have hmem := (chartEvaluationKernel X d U (p + q)).toAddSubgroup.zsmul_mem
    (htransport (p + q) (Nat.add_comm q p))
    (((-1 : ℤˣ) ^ (q * p) : ℤˣ) : ℤ)
  change _ ∈ chartEvaluationKernel X d U (p + q) at hmem
  refine (show deRhamFormProduct A p q a b = _ from ?_) ▸ hmem
  apply Subtype.ext
  exact (deRhamForm_mul_anticomm a b).trans (by rw [Units.smul_def]; rfl)

end HodgeLean.Foundations.Motives
