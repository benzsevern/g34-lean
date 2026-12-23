module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalSurface
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor

@[expose] public section

/-! Alignment of surface coordinates and contraction of rational classes. -/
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

theorem cqa_surface_line_finrank (Y : Over (Spec ↧ℂ))
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3) :
    Module.finrank ℂ (cq9_line Y W.Vs) = 1 := by
  letI := (finiteBetti_abelian Y).finite 1
  rw [← cqa_line_two, ← cqa_cupEquivC_range, LinearEquiv.finrank_map_eq]
  exact HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank ℂ
    (ℂ ⊗[ℚ] HQ Y 1) W.Vs 2 (cq9_surface_rank Y hY W)

theorem cqa_surface_line_multiple (Y : Over (Spec ↧ℂ))
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (w z : ℂ ⊗[ℚ] HQ Y 2) (hw : w ∈ cq9_line Y W.Vs) (hz : z ∈ cq9_line Y W.Vs)
    (hw0 : w ≠ 0) (hz0 : z ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ t • w = z := by
  let S := cq9_line Y W.Vs
  have hn : (⟨w, hw⟩ : S) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) (⟨w, hw⟩ : S) hn).mp
    (cqa_surface_line_finrank Y hY W) (⟨z, hz⟩ : S)
  have htz : t • w = z := congrArg S.subtype ht
  refine ⟨t, ?_, htz⟩
  intro h
  apply hz0
  rw [← htz, h, zero_smul]

theorem cqa_class_complexify_tensor (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2) (ξ : HQ (A ⊗ Y) 8)
    (c : ℂ) (u ub : ℂ ⊗[ℚ] HQ A 6) (w wb : ℂ ⊗[ℚ] HQ Y 2)
    (hξ : (1 : ℂ) ⊗ₜ[ℚ] ξ = c • cq8_crossC A Y 6 2 u w +
      conj c • cq8_crossC A Y 6 2 ub wb) (y : HQ Y 2) :
    (1 : ℂ) ⊗ₜ[ℚ] cqa_class A Y hY ξ y =
      cq9_contract Y (cqa_integration Y hY).toLinearMap ((1 : ℂ) ⊗ₜ[ℚ] y)
        (cq9_matched c u ub w wb) := by
  have ht : TensorProduct.lift (cq8_crossC A Y 6 2) (cq9_matched c u ub w wb) =
      (1 : ℂ) ⊗ₜ[ℚ] ξ := by
    simp only [cq9_matched, map_add, map_smul, TensorProduct.lift.tmul]
    exact hξ.symm
  have h := cqa_projection_tensor_core A Y hY (cq9_matched c u ub w wb) ((1 : ℂ) ⊗ₜ[ℚ] y)
  rw [ht] at h
  simpa only [cqa_class, LinearMap.baseChange_tmul, CupProduct.cupC_tmul, mul_one] using h

theorem cqa_classes_independent_of_coordinates (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : TopologicalSpace.dim Y.left = 2)
    (W : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hW : letI := (finiteBetti_abelian Y).finite 1; W.IsWeilType)
    (ξ : HQ (A ⊗ Y) 8) (y₀ y₁ : HQ Y 2)
    (u : ℂ ⊗[ℚ] HQ A 6) (w : ℂ ⊗[ℚ] HQ Y 2) (c a : ℂ)
    (hξ : (1 : ℂ) ⊗ₜ[ℚ] ξ = c • cq8_crossC A Y 6 2 u w +
      conj c • cq8_crossC A Y 6 2 (HodgeBlocks.sigmaQ (HQ A 6) u)
        (HodgeBlocks.sigmaQ (HQ Y 2) w))
    (hy₀ : (1 : ℂ) ⊗ₜ[ℚ] y₀ = a • w + conj a • HodgeBlocks.sigmaQ (HQ Y 2) w)
    (hy₁ : (1 : ℂ) ⊗ₜ[ℚ] y₁ = (((1 + cp_zeta) ^ 2) * a) • w +
      conj (((1 + cp_zeta) ^ 2) * a) • HodgeBlocks.sigmaQ (HQ Y 2) w)
    (hw : w ∈ cq9_line Y W.Vs) (hw0 : w ≠ 0)
    (hu : LinearIndependent ℂ (![u, HodgeBlocks.sigmaQ (HQ A 6) u] : Fin 2 → ℂ ⊗[ℚ] HQ A 6))
    (hc : c ≠ 0) (ha : a ≠ 0) :
    LinearIndependent ℚ (![cqa_class A Y hY ξ y₀, cqa_class A Y hY ξ y₁] : Fin 2 → HQ A 6) := by
  have hC : LinearIndependent ℂ
      (![(1 : ℂ) ⊗ₜ[ℚ] cqa_class A Y hY ξ y₀,
        (1 : ℂ) ⊗ₜ[ℚ] cqa_class A Y hY ξ y₁] : Fin 2 → ℂ ⊗[ℚ] HQ A 6) := by
    rw [cqa_class_complexify_tensor A Y hY ξ c u _ w _ hξ y₀,
      cqa_class_complexify_tensor A Y hY ξ c u _ w _ hξ y₁, hy₀, hy₁]
    exact cq9_contract_independent Y hY W hW (cqa_integration Y hY) w hw hw0
      u (HodgeBlocks.sigmaQ (HQ A 6) u) hu c a hc ha
  have hQ := hC.restrict_scalars' ℚ
  apply LinearIndependent.of_comp (HodgeBlocks.complexify (HQ A 6))
  convert hQ using 1
  funext i
  fin_cases i <;> rfl

end HodgeLean.Foundations.Program
