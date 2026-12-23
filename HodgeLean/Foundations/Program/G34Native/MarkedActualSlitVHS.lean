module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualSlitVHSProofs

/-!
On the printed positive slit, the package gives an implication from the full-base
polarized-family witness to the actual lattice-filtration and factor VHS comparisons.
Continuation beyond the positive slit is outside its scope.
-/

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => global_projection_isCoveringMap
local notation "hmonoActual" => printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- The actual marked slit has the selected Prym filtration, and its polarized VHS
agrees with the selected factor in both filtration and polarization.
Source: G34 v1.5, §3.2 Lemma 3.3, §8.1 Lemma 8.2, and Appendix A (checked against source). -/
public theorem actualSlit_filtration_and_vhs_comparisons
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)) :
    let V := b2b_vhs (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) h
    (∀ b hb,
      let k := select (point b hb)
      MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
        ((Factor k).filtration (Cover k)).comap
          (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom)) ∧
    (∀ b hb, (V.F 1 b).map ((actualPeriodDualComparison b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb)))) ∧
    (∀ b hb x y,
      let k := select (point b hb)
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (actualPeriodDualComparison b hb x)
          (actualPeriodDualComparison b hb y)) :=
  actualSlit_filtration_and_vhs_comparisons_aux h

set_option maxHeartbeats 400000 in
example
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)) :
    (∀ b hb,
      let k := select (point b hb)
      MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
        ((Factor k).filtration (Cover k)).comap
          (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom)) :=
  (actualSlit_filtration_and_vhs_comparisons h).1

#print axioms actualSlit_filtration_and_vhs_comparisons

end HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
