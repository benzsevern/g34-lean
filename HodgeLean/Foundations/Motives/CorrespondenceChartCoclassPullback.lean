module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalClassCoordinate
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator

@[expose] public section

/-! # Exact normalized coclasses under original chart parametrizations -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalized chart-local coclass pulls back to the original normalized
complex point coclass through the original chart-model pair map. -/
theorem normalizedChartCoclass_chartModelEmbedding_pullback
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    relativeCohomologyMap ℚ (2 * d) (chartModelEmbeddingPair d e x hx)
      (normalizedRelativeCoclass (localClassOfChart d e x hx)
        (localClassOfChart_ne_zero d e x hx)) = normalizedPointCoclass d := by
  apply normalizedRelativeCoclass_unique (standardComplexLocalClass_ne_zero_for_chart d)
    (span_standardComplexLocalClass_eq_top_for_chart d)
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  exact normalizedRelativeCoclass_pairing_self (localClassOfChart d e x hx)
    (localClassOfChart_ne_zero d e x hx)

end HodgeLean.Foundations.Motives
