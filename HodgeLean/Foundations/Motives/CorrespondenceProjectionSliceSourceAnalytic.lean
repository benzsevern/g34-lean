module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceSourceChart
public import HodgeLean.Foundations.Motives.CorrespondenceProductChartTransition

@[expose] public section

/-! # Analyticity of original projection-normal source charts -/
noncomputable section
open HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual concatenated first-factor and identity normal-coordinate
source chart is analytic in the original product manifold model.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
theorem projectionSliceSourceChart_contMDiffOn
    {M : Type} [TopologicalSpace M] (n p : ℕ) [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source) :
    ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin p → ℂ)) 𝓘(ℂ, Fin (n + p) → ℂ) ω
      (projectionSliceSourceChart n p l) (projectionSliceSourceChart n p l).source := by
  let U := l.source ×ˢ (Set.univ : Set (Fin p → ℂ))
  have hf : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin p → ℂ)) 𝓘(ℂ, Fin n → ℂ) ω
      (fun z => l z.1) U := hl.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
  have hs : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin p → ℂ)) 𝓘(ℂ, Fin p → ℂ) ω
      Prod.snd U := contMDiff_snd.contMDiffOn
  have hp : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin p → ℂ))
      𝓘(ℂ, (Fin n → ℂ) × (Fin p → ℂ)) ω (fun z => (l z.1, z.2)) U :=
    (contMDiffOn_prod_module_iff _).mpr ⟨hf, hs⟩
  have ha : ContMDiffOn 𝓘(ℂ, (Fin n → ℂ) × (Fin p → ℂ)) 𝓘(ℂ, Fin (n + p) → ℂ) ω
      (a3b5_appendCoordinatesEquiv n p) Set.univ :=
    (a3b5_appendCoordinatesEquiv n p).contDiff.contMDiff.contMDiffOn
  change ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin p → ℂ)) 𝓘(ℂ, Fin (n + p) → ℂ) ω
    (fun z => a3b5_appendCoordinatesEquiv n p (l z.1, z.2))
    ((l.source ×ˢ Set.univ) ∩ (fun z => (l z.1, z.2)) ⁻¹' Set.univ)
  simp only [Set.preimage_univ, Set.inter_univ]
  exact ha.comp hp (fun _ _ => Set.mem_univ _)

end HodgeLean.Foundations.Motives
