module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumnsProofs

/-! Implication from unipotent coordinate monodromy, coverage of the rescaled slit by the
punctured polydisc, and a graph chart of the untwisted plane (transverse to a fixed kernel
at every lift, with origin columns transverse at `0`) to `MarkedFullSlitFrame.HasColumns`. -/

public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns

set_option maxHeartbeats 400000 in
/-- The common analytic columns on the rescaled slit: Schmid's local columns at each
punctured point and the origin columns glue along a graph chart of the untwisted plane.
Source: G34 v1.5, §8.2 (`ψ` holomorphic on the polydisc, before Lemma 8.3) and Lemma 8.3
(`V_par,C = I_C ⊕ F₀¹`); Schmid, Invent. Math. 22 (1973), (4.12), p. 233;
`schmid_polydisc_extension_aux` and `boundary_graph_columns`. -/
theorem hasColumns_of_graph_chart
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (hslit : ∀ t : marked_smoothing_domain W,
      MarkedFullSlitFrame.pullback D t.val ∈ boundary_punctured 17)
    (hgraph : ∃ π : D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference))) → ℂ),
      (∀ z, Disjoint (boundary_untwisted D.variation (fun _ ↦ D.reference) z 1)
        (LinearMap.ker π)) ∧
      ∃ U₀ : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U₀ ∧
        ∃ τ : Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference))) →
            (Fin 17 → ℂ) → D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference),
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) U₀) ∧
          (∀ z, (boundary_cover 17 z).val ∈ U₀ →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
              boundary_untwisted D.variation (fun _ ↦ D.reference) z 1) ∧
          LinearIndependent ℂ (fun i ↦ π (τ i 0))) :
    MarkedFullSlitFrame.HasColumns D :=
  hasColumns_of_graph_chart_aux D hu hslit hgraph

example := @hasColumns_of_graph_chart

#print axioms hasColumns_of_graph_chart

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns
