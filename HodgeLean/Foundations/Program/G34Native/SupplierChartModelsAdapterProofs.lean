module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartModelsAdapterDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierBranchEnumeration
public import HodgeLean.Adapters.ExpHolomorphic

@[expose] public section

/-! # Proofs for `HodgeLean.Foundations.Program.G34Native.SupplierChartModelsAdapter` -/

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program

theorem supplierChartCurveModels_proj_holomorphic_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker cover.C) := by
  letI := M.chartY
  letI := M.manifoldY
  haveI := M.integralC
  haveI := M.smoothC
  haveI := M.integralY
  haveI := M.smoothY
  have hcomp : rsq_proj S.χ.ker cover.C = M.eY.symm ∘ Point.map M.qC ∘ M.eC := by
    funext x
    simp only [Function.comp_apply, M.q_square, Homeomorph.symm_apply_apply]
  rw [hcomp]
  exact M.eY_inv_holomorphic.comp
    ((HodgeLean.Adapters.spec_contMDiff_pointMap M.C₀ M.Y
      (TopologicalSpace.dim M.C₀.left) (TopologicalSpace.dim M.Y.left) M.qC).comp
        M.eC_holomorphic)

theorem supplierChartCurveModels_action_holomorphic_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) (u : S.H ⧸ S.χ.ker) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : rsq_Quot S.χ.ker cover.C ↦ u • y) := by
  letI := M.chartY
  letI := M.manifoldY
  haveI := M.integralY
  haveI := M.smoothY
  have hcomp : (fun y : rsq_Quot S.χ.ker cover.C ↦ u • y) =
      M.eY.symm ∘ Point.map (M.a u) ∘ M.eY := by
    funext y
    simp only [Function.comp_apply, M.point_action, Homeomorph.symm_apply_apply]
  rw [hcomp]
  exact M.eY_inv_holomorphic.comp
    ((HodgeLean.Adapters.spec_contMDiff_pointMap M.Y M.Y
      (TopologicalSpace.dim M.Y.left) (TopologicalSpace.dim M.Y.left) (M.a u)).comp
        M.eY_holomorphic)

theorem supplierChartBranch_nonempty_of_eq_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S)
    (hL : papersExpsList S.H S.χ (List.ofFn cover.root) = supplier_chart_exponents S) :
    Nonempty (SupplierChartBranchEnumeration M) := by
  letI := M.chartY
  letI := M.manifoldY
  obtain ⟨y, rot, hinj, hrot, hbr⟩ := supplierChart_branch_enumeration_of_eq cover S
    (supplierChartCurveModels_proj_holomorphic_aux M)
    (supplierChartCurveModels_action_holomorphic_aux M) _ hL
  exact ⟨SupplierChartBranchEnumeration.ofCoarsen M y rot hinj hrot hbr⟩

end HodgeLean.Foundations.Program
