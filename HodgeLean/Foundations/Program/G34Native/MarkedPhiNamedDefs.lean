module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPeriodMarkings
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
public import HodgeLean.Foundations.Program.G34Native.MarkedParabolicProducer

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)

set_option maxHeartbeats 400000 in
/-- Select the period in the printed normalization of the reference marking.
Source: MarkedPeriodMarkingsChecks, printed embedding and graph-period example. -/
noncomputable def marked_normalized_positive_slit_period
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol) :
    {period : Base → Period //
      MapsTo period (marked_smoothing_domain W : Set Base) (wtr_Domain 4 : Set Period) ∧
      ∀ t : marked_smoothing_domain W,
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
          ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
          b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t))} := by
  have h :
    ∃ period : Base → Period,
      MapsTo period (marked_smoothing_domain W : Set Base) (wtr_Domain 4 : Set Period) ∧
      ∀ t : marked_smoothing_domain W,
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
          ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
          b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)) := by
    classical
    have heigenvalue : 2 * hp_embed g34b_ω + 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
      rw [parabolic_embedding_omega, skelg34_omega]
      ring
    have supply (t : marked_smoothing_domain W) :=
      weil_normalized_eigenspace_graph_marking 3 1 (by norm_num) _
        υ (e₀ t) (hJ t) (hpol t) (g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily (s t))
    have chooseMark (t : marked_smoothing_domain W) := supply t
    dsimp only at chooseMark
    rw [← heigenvalue] at chooseMark
    choose mark _hmark hdim hpos hframe using chooseMark
    obtain ⟨period, mapsTo, graph⟩ :=
      marked_smoothing_graph_period W s (2 * hp_embed g34b_ω + 1) mark hdim hpos
    exact ⟨period, mapsTo, fun t ↦ hframe t ⟨period t, mapsTo t.property⟩ (graph t)⟩
  exact ⟨h.choose, h.choose_spec⟩

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol) :
    MapsTo (marked_normalized_positive_slit_period W s υ e₀ hJ hpol).val
      (marked_smoothing_domain W : Set Base) (wtr_Domain 4 : Set Period) :=
  (marked_normalized_positive_slit_period W s υ e₀ hJ hpol).property.1

end HodgeLean.Foundations.Program.G34Native
