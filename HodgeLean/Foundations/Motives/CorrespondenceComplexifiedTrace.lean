module

public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # The complexification of the actual normalized trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The complex scalar extension of the retained rational trace. -/
def complexifiedTrace (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    ℂ ⊗[ℚ] HQ X (2 * n) →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap.comp ((trace X n).baseChange ℂ)

/-- On a pure tensor the extended trace is the scalar times the retained rational value. -/
theorem complexifiedTrace_tmul (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (z : ℂ) (a : HQ X (2 * n)) :
    complexifiedTrace X n (z ⊗ₜ[ℚ] a) = z * (trace X n a : ℂ) := by
  change (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ)
    ((trace X n).baseChange ℂ (z ⊗ₜ[ℚ] a)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  exact mul_comm _ _

end HodgeLean.Foundations.Motives
