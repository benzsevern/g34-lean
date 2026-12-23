module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalDefs

@[expose] public section

/-! Final assembly statements with open auxiliary bodies. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_projection_tensor_core (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (t : (ℂ ⊗[ℚ] HQ A 6) ⊗[ℂ] (ℂ ⊗[ℚ] HQ Y 2))
    (y : ℂ ⊗[ℚ] HQ Y 2) :
    (cqa_projection A Y hY).baseChange ℂ
      ((cupProductOf (A ⊗ Y)).cupC rfl
        (TensorProduct.lift (cq8_crossC A Y 6 2) t)
        ((homPullback (snd A Y) 2).baseChange ℂ y)) =
      cq9_contract Y (cqa_integration Y hY).toLinearMap y t := by
  have he :
      ((cqa_projection A Y hY).baseChange ℂ).comp
        (((cupProductOf (A ⊗ Y)).cupC rfl).flip
          ((homPullback (snd A Y) 2).baseChange ℂ y) |>.comp
            (TensorProduct.lift (cq8_crossC A Y 6 2))) =
      cq9_contract Y (cqa_integration Y hY).toLinearMap y := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul]
    rw [cq9_cross_cup]
    rw [cq8_crossC_normalization A Y (cqa_integration Y hY).toLinearMap
      (cqa_projection A Y hY)
      (fun a b => cq_projectionMap_cross A Y (cqa_integration Y hY) _
        (cq_degree_one_product_equiv A Y).choose_spec.1
        (cq_degree_one_product_equiv A Y).choose_spec.2 a b)]
    rfl
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using
    LinearMap.congr_fun he t

end HodgeLean.Foundations.Program
