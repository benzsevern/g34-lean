module

public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleTangentialCenteredSource
public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleChartRestriction

@[expose] public section

/-! # Literal normal coclasses under actual tangential centering -/

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.QuotientDuality

/-- Tangential centering retains the literal original normal coclass on each actual chart neighborhood. Source:
properCycle_tangential_centered_chart and chartNormalProjectionCoclass, whose point maps retain the original normal
coordinate. -/
lemma properCycle_tangential_centered_coclass
    {M : Type} [TopologicalSpace M] (r d : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin d → ℂ))) (v : Fin r → ℂ)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hb : ∀ y ∈ (properCycle_tangential_centered_chart r d e v).source,
      y ∈ S ↔ ((properCycle_tangential_centered_chart r d e v) y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source)
    (hWb : W ⊆ (properCycle_tangential_centered_chart r d e v).source) :
    chartNormalProjectionCoclass (Fin r → ℂ) d
      (properCycle_tangential_centered_chart r d e v) S hb W hWb =
    chartNormalProjectionCoclass (Fin r → ℂ) d e S hS W hW := rfl

end HodgeLean.Foundations.QuotientDuality
