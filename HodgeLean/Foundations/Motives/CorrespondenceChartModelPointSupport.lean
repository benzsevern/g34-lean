module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCoclassPullback
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportTransport

@[expose] public section

/-! # Exact point supports of the original chart-model maps -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The continuous map underlying the original chart-model pair map. -/
def chartModelContinuousMap {M : Type} [TopologicalSpace M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    C(Fin d → ℂ, M) :=
  ⟨chartModelEmbedding d e x hx,
    ((chartModelEmbedding d e x hx).isOpenEmbedding (chartModelEmbedding_source d e x hx)).continuous⟩

/-- The inverse image of the actual point support is the original zero-coordinate support. -/
theorem chartModelPointSupport_preimage {M : Type} [TopologicalSpace M] [T1Space M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    (⟨{x}, isClosed_singleton⟩ : Closeds M).preimage (chartModelContinuousMap d e x hx).continuous =
      ccm17_zeroSupport (TopCat.of (Fin d → ℂ)) d (ContinuousMap.id (Fin d → ℂ)) := by
  ext z
  change chartModelEmbedding d e x hx z = x ↔ z = 0
  constructor
  · intro hz
    apply chartModelEmbedding_injective d e x hx
    exact hz.trans (chartModelEmbedding_zero d e x hx).symm
  · rintro rfl
    exact chartModelEmbedding_zero d e x hx

end HodgeLean.Foundations.Motives
