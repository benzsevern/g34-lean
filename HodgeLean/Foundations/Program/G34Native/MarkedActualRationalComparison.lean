module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparisonProofs

/-! Implication from polarization of the constructed full-base Prym torus family
to the filtration and polarization comparisons on the printed positive slit. -/

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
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
/-- Evaluate the rational comparison on the same marked integral period.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemmas 3.3 and 3.5, §7 Proposition 7.1, and §8 Lemma 8.2 (checked against source).
The proof of Lemma 3.3 identifies rational homology. Lemma 3.5 gives discriminant
constancy, Proposition 7.1 compares the Hermitian and parabolic forms up to rational
scaling and possible conjugation, and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
public theorem actualPeriodDualComparison_eval
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) (l : (ActualPeriods).fiber b) :
    let k := select (point b hb)
    (Factor k).h1 (Cover k) (actualPeriodDualComparison b hb x) (actualPeriodMark b hb l) =
      x l := actualPeriodDualComparison_eval_aux b hb x l

set_option maxHeartbeats 400000 in
/-- Apply the selected-factor comparison to the actual marked periods and their rational dual.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2 Lemma 3.3 (TeX label `lem:weiltype`), §7 Proposition 7.1, and §8.1 Lemma 8.2 (checked against source).
Lemma 3.3 identifies the factor's rational homology. Proposition 7.1 compares the
Hermitian and parabolic forms up to rational scaling and possible conjugation,
and Lemma 8.2 supplies the local base-change context.
The exact comparison uses the repository construction on the selected printed slit. -/
public theorem actual_selectedFactor_vhs_comparisons
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)) :
    let V := b2b_vhs (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) h
    (∀ b hb, (V.F 1 b).map ((actualPeriodDualComparison b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb)))) ∧
    (∀ b hb x y,
      let k := select (point b hb)
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (actualPeriodDualComparison b hb x)
          (actualPeriodDualComparison b hb y)) := actual_selectedFactor_vhs_comparisons_aux h

set_option maxHeartbeats 400000 in
/-- Pull back the selected Prym lattice filtration along the actual period mark on the
positive slit in the radius-one normalization of the Kummer root chart.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5 §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source).
Lemma 3.3 supplies the Hodge-theoretic setting and Lemma 8.2 the local Kummer base change.
The exact marked equality specializes `marked_selectedFactor_filtration_pullback`. -/
public theorem actual_selectedFactor_filtrationPullback
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := select (point b hb)
    MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
      ((Factor k).filtration (Cover k)).comap
        (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom) :=
  actual_selectedFactor_filtrationPullback_aux b hb


set_option maxHeartbeats 400000 in
example :
    let b := boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
    let hb := marked_root_plumbing_reference_pos
    let k := select (point b hb)
    MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
      ((Factor k).filtration (Cover k)).comap
        (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom) := by
  exact actual_selectedFactor_filtrationPullback _ _

#print axioms actual_selectedFactor_filtrationPullback

#print axioms actualPeriodDualComparison_eval
#print axioms actual_selectedFactor_vhs_comparisons

end HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
