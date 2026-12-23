module

public import HodgeLean.Papers.G34.Assembly.PrymSlitDatumDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualReferenceDual

@[expose] public section

/-!
# The choice-free evaluation law of the period comparison (Leray chain D, unit F′1): proofs

One `_aux` body per statement of `PrymSlitDatum`; the public wrappers are there.

 `selectedFactorPeriodsOfAmbient_h1` gives a mark `e` of the saturated periods into the factor
lattice, with underlying vector the ambient image and with the factor's character map evaluating as
the period evaluation; the ambient image of `saturationMark l` is also the underlying vector of
`actualPeriodMark l` (`G34ActualReferenceDual.actualPeriodMark_coe`), so
`e (saturationMark l) = actualPeriodMark l`, and `actualPeriodDualComparison_eval` finishes.
Integrality follows because `slitPrymMark` is an equivalence. Separate lemmas for `slitPrymMark` and
the period evaluations are not needed in this form: the public `selectedFactorPeriodsOfAmbient_h1`
already carries their content, and `slitPrymMark` unfolds by `rfl`.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- Membership in the integral dual lattice is integrality of every value.
Source: the definition of `integralDualLattice`. -/
theorem mem_integralDualLattice (b : boundary_punctured 17)
    (x : b2b_dual ((ActualPeriods).fiber b)) :
    x ∈ integralDualLattice b ↔ ∀ l, ∃ m : ℤ, x l = (m : ℚ) :=
  Iff.rfl

set_option maxHeartbeats 400000 in
/-- The slit ambient mark intertwines the Prym numerator with the factor's group-ring
endomorphism (the compatibility `slitPrymMark` is built with; the body of the private
`MarkedFullBaseSlitPeriodComparison.slitAmbientMark_numerator`, copied).
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit` and the definitions of
`MarkedFullBasePrymTransport.slitAmbientMark` and `MarkedFullBasePrymTransport.numerator`. -/
theorem slitAmbientMark_numerator
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : (MarkedPrintedBaseComparison.fullBasePeriods hcoverActual hmonoActual walksActual).fiber b) :
    MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
        (MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual b x) =
      b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor (select (point b hb))).coefficient
        (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb x) := by
  let A := MarkedPrintedBaseComparison.fullBasePeriods hcoverActual hmonoActual walksActual
  let a := MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual
  let k := MarkedPrintedBaseComparison.fullBaseIndex b
  have compat (k' : PrintedCoverIndex) (hk : k = k') :
      let m : A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k').C :=
        hk ▸ (LinearEquiv.refl ℤ _ :
          A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k).C)
      m (a b x) = b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor k').coefficient (m x) := by
    cases hk
    rfl
  exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Body of `actualPeriodDualComparison_periodEval`. -/
theorem actualPeriodDualComparison_periodEval_aux (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) (l : (ActualPeriods).fiber b) :
    b63g4_periodEval ((Family).fiber (select (point b hb))).X
        (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb l)
        (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) = x l := by
  have hsel := selectedFactorPeriodsOfAmbient_h1 select markedRootPlumbingRadius
    (fun a ha ↦ (point a ha).property)
    (MarkedPrintedBaseComparison.fullBasePeriods hcoverActual hmonoActual walksActual)
    (MarkedFullBasePrymTransport.numerator hcoverActual hmonoActual walksActual)
    (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual)
    slitAmbientMark_numerator b hb
  obtain ⟨e, he, hh⟩ := hsel
  have hm : e (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b l) =
      MarkedActualRationalComparison.actualPeriodMark b hb l :=
    Subtype.ext ((he _).trans (G34ActualReferenceDual.actualPeriodMark_coe b hb l).symm)
  have h1 := hh (MarkedActualRationalComparison.actualPeriodDualComparison b hb x)
    (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b l)
  have h2 := (congrArg (fun q ↦ (markedPrintedGeometricPrymFamily.factor (select (point b hb))).h1
      (markedPrintedGeometricPrymFamily.cover (select (point b hb)))
      (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) q) hm).trans
    (MarkedActualRationalComparison.actualPeriodDualComparison_eval b hb x l)
  exact h1.symm.trans h2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Body of `actualPeriodDualComparison_integral`. -/
theorem actualPeriodDualComparison_integral_aux (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (x : b2b_dual ((ActualPeriods).fiber b)) :
    x ∈ integralDualLattice b ↔ ∀ l, ∃ m : ℤ,
      b63g4_periodEval ((Family).fiber (select (point b hb))).X l
        (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) = (m : ℚ) := by
  refine (mem_integralDualLattice b x).trans ⟨fun hx l ↦ ?_, fun h l ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hx
      ((MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb).symm l)
    refine ⟨m, ?_⟩
    have h := actualPeriodDualComparison_periodEval_aux b hb x
      ((MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb).symm l)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.trans hm
  · obtain ⟨m, hm⟩ :=
      h (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb l)
    exact ⟨m, (actualPeriodDualComparison_periodEval_aux b hb x l).symm.trans hm⟩

#print axioms mem_integralDualLattice
#print axioms slitAmbientMark_numerator
#print axioms actualPeriodDualComparison_periodEval_aux
#print axioms actualPeriodDualComparison_integral_aux

end HodgeLean.Papers.G34.G34PrymSlitDatum
