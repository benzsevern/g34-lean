module

public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-! # Holomorphic local projections for the horizontal slice argument -/
noncomputable section
open Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- Applying a local graph projection to a holomorphic reference-valued map
produces a holomorphic section of the moving Hodge step.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1, local period charts. -/
theorem boundary_graphProjection_action_holomorphic
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) (U : Set B) (hU : IsSimplyConnected U)
    (hUo : IsOpen U) (b₀ : U) (p : ℤ) (W : Set B)
    (hW : W ⊆ d1_chartDomain V U hU b₀ p 1)
    (σ : B → V.L.cFiber b₀) (hσ : d1_IsHolomorphicOn E σ W) :
    d1_IsHolomorphicOn E
      (fun b ↦ d1_graphProjection V.weight (d1_refFiltration V b₀)
        (d1_periodMap V U hU b₀ b) p (σ b)) W := by
  classical
  let β := Module.finBasis ℂ (V.L.cFiber b₀)
  let P := fun b ↦ d1_graphProjection V.weight (d1_refFiltration V b₀)
    (d1_periodMap V U hU b₀ b) p
  have hM := contMDiffOn_pi_space.mp
    (d1_chartPeriod_holomorphic V U hU hUo b₀ p 1) (0 : Fin 1)
  change ContMDiffOn _ _ _ (d1_coord _ ∘ σ) W at hσ
  change ContMDiffOn _ _ _ (fun b j ↦ β.repr (P b (σ b)) j) W
  refine contMDiffOn_pi_space.mpr fun j ↦ ?_
  have hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω
      (fun b ↦ ∑ k, LinearMap.toMatrix β β (P b) j k * β.repr (σ b) k) W := by
    refine contMDiffOn_finsetSum fun k _ ↦ ?_
    have hentry : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω
        (fun b ↦ LinearMap.toMatrix β β (P b) j k) W := by
      simpa [d1_chartPeriod, d1_chartCoord, P, β] using
        ((contMDiffOn_pi_space.mp (contMDiffOn_pi_space.mp hM j) k).mono hW)
    exact hentry.mul (contMDiffOn_pi_space.mp hσ k)
  convert hs using 1
  funext b
  exact (congrFun (LinearMap.toMatrix_mulVec_repr (v₁ := β) (v₂ := β) (P b) (σ b)) j).symm

#print axioms boundary_graphProjection_action_holomorphic
end HodgeLean.Foundations.Program
