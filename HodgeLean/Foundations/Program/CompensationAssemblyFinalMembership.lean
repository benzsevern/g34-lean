module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalIndependence
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCoordinates
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor

@[expose] public section

/-! Membership of a contraction in the sum of its two input lines. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_contract_mem_sup {U : Type*} [AddCommGroup U] [Module ℂ U]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (I : HQ Y 4 →ₗ[ℚ] ℚ) (y w wb : ℂ ⊗[ℚ] HQ Y 2)
    (c : ℂ) (u ub : U) (S T : Submodule ℂ U) (hu : u ∈ S) (hub : ub ∈ T) :
    cq9_contract Y I y (cq9_matched c u ub w wb) ∈ S ⊔ T := by
  have he (v : U) (t : ℂ ⊗[ℚ] HQ Y 2) :
      cq9_contract Y I y (v ⊗ₜ[ℂ] t) = cq8_scalarC I ((cupProductOf Y).cupC rfl t y) • v := by
    simp only [cq9_contract, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.flip_apply]
    rfl
  rw [cq9_matched, map_add, map_smul, map_smul, he, he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hu)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right hub)))

end HodgeLean.Foundations.Program
