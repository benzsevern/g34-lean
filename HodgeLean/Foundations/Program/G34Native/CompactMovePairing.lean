module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CompactMovePairingProofs

/-! # `compactMove` preserves the pairing (Route E, Unit E4)

Implication from the global sheet covering `hcover`, the named vertical monodromy `hmono` and any choice of
walks `walks` to: (E4a) every base path class is the class of a walk of common-window sphere charts (Unit E3)
whose fibre move, read in the `centreCover` fibres, preserves the period-marked forms
`CommonPrymVariation.form fullBaseIndex`; (E4b) the compact move `compactMove (printedCommonWindowFamily hcover
hmono) walks path` preserves those forms on integral `H₁`; (E4c) the period transport of
`fullBasePeriods hcover hmono walks` preserves them, in exactly the form of the `hflat` binder of
`full_base_ambient_polarization_of_holomorphic_and_flat`. No `HasMatchedCrossings` binder is used.

Not claimed: the named sibling consumer `flat_of_compactMove_pairing` (Unit E5), the holomorphic-subbundle
input `hhol`, or the monodromy input `hmono`.
-/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.CompactMovePairing

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

set_option maxHeartbeats 400000 in
/-- Unit E4a: every base path class is the class of a chart walk of the printed family whose fibre move,
read in the `centreCover` fibres through the family's `fibre`, preserves the period-marked forms. The walk
subdivides a representative path into segments inside common windows (Lebesgue number) and uses at each
segment a chart of `printedCommonWindow_chartStep_form` (Unit E3).
Source: Hatcher, *Algebraic Topology*, §1.2 (subdivision of paths) and §4.2 (transport in a fibre bundle is
chart by chart); `printedCommonWindow_chartStep_form`; `lebesgue_number_lemma_of_metric`. Paper: G34 v1.5
(`weil-qsqrt3-v1.5`), §3.2, proof of Lemma 3.5. -/
theorem printedCommonWindow_exists_formWalk
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) {b c : boundary_punctured 17}
    (path : Path.Homotopic.Quotient b c) :
    ∃ walk : CompactChartWalk (printedCommonWindowFamily hcover hmono).projection b c,
      pathClass walk = path ∧
      ∀ x y : b6m_H1 (centreCover b).C,
        CommonPrymVariation.form fullBaseIndex c
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) x))
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) y)) =
          CommonPrymVariation.form fullBaseIndex b
            (CommonPrymVariation.periodMark (centreCover b) x)
            (CommonPrymVariation.periodMark (centreCover b) y) :=
  printedCommonWindow_exists_formWalk_aux hcover hmono path

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) {b c : boundary_punctured 17}
    (path : Path.Homotopic.Quotient b c) :
    ∃ walk : CompactChartWalk (printedCommonWindowFamily hcover hmono).projection b c,
      pathClass walk = path ∧
      ∀ x y : b6m_H1 (centreCover b).C,
        CommonPrymVariation.form fullBaseIndex c
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) x))
            (CommonPrymVariation.periodMark (centreCover c)
              (b6m_H1Equiv ((((printedCommonWindowFamily hcover hmono).fibre b).trans
                (fibreMove walk)).trans ((printedCommonWindowFamily hcover hmono).fibre c).symm) y)) =
          CommonPrymVariation.form fullBaseIndex b
            (CommonPrymVariation.periodMark (centreCover b) x)
            (CommonPrymVariation.periodMark (centreCover b) y) :=
  printedCommonWindow_exists_formWalk hcover hmono path

set_option maxHeartbeats 400000 in
/-- Unit E4b: the compact move of the printed family along any path class preserves the period-marked
intersection forms on integral `H₁`. The selected walk of `walks` and the form-preserving walk of E4a have the
same class, so they induce the same map on `H₁` (`chartWalk_homotopy_invariant`).
Source: `chartWalk_homotopy_invariant` (`CompactChartContinuation.lean:19`); Farb–Margalit, *A Primer on
Mapping Class Groups*, §6.1 (orientation-preserving homeomorphisms preserve the algebraic intersection form).
Paper: G34 v1.5 (`weil-qsqrt3-v1.5`), §3.2, proof of Lemma 3.5. -/
theorem compactMove_pairing
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x y : b6m_H1 (centreCover b).C) :
    CommonPrymVariation.form fullBaseIndex c
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) x))
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) y)) =
      CommonPrymVariation.form fullBaseIndex b
        (CommonPrymVariation.periodMark (centreCover b) x)
        (CommonPrymVariation.periodMark (centreCover b) y) :=
  compactMove_pairing_aux hcover hmono walks path x y

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x y : b6m_H1 (centreCover b).C) :
    CommonPrymVariation.form fullBaseIndex c
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) x))
        (CommonPrymVariation.periodMark (centreCover c)
          (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) y)) =
      CommonPrymVariation.form fullBaseIndex b
        (CommonPrymVariation.periodMark (centreCover b) x)
        (CommonPrymVariation.periodMark (centreCover b) y) :=
  compactMove_pairing hcover hmono walks path x y

set_option maxHeartbeats 400000 in
/-- Unit E4c: the period transport of `fullBasePeriods` preserves the ambient forms, stated exactly as the
`hflat` binder of `full_base_ambient_polarization_of_holomorphic_and_flat`
(`MarkedFullBaseAmbientPolarization.lean:37`): `QL b' (transport γ x) (transport γ y) = QL b x y` with
`QL = CommonPrymVariation.form fullBaseIndex` and `L = fullBasePeriods hcover hmono walks`. The transport is
`periodMark ∘ b6m_H1Equiv (compactMove …) ∘ periodMark⁻¹` (`CommonPrymVariation.lattice`, by `rfl`), so this is
E4b at `periodMark⁻¹ x`, `periodMark⁻¹ y`.
Source: `compactMove_pairing`; `CommonPrymVariation.lattice` (`CommonPrymVariationDefs.lean:33`). Paper: G34
v1.5 (`weil-qsqrt3-v1.5`), §3.2, proof of Lemma 3.5. -/
theorem compactMove_flat
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    ∀ (b b' : boundary_punctured 17) (γ : Path.Homotopic.Quotient b b')
      (x y : (fullBasePeriods hcover hmono walks).fiber b),
      CommonPrymVariation.form fullBaseIndex b'
          ((fullBasePeriods hcover hmono walks).transport γ x)
          ((fullBasePeriods hcover hmono walks).transport γ y) =
        CommonPrymVariation.form fullBaseIndex b x y :=
  compactMove_flat_aux hcover hmono walks

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    ∀ (b b' : boundary_punctured 17) (γ : Path.Homotopic.Quotient b b')
      (x y : (fullBasePeriods hcover hmono walks).fiber b),
      CommonPrymVariation.form fullBaseIndex b'
          ((fullBasePeriods hcover hmono walks).transport γ x)
          ((fullBasePeriods hcover hmono walks).transport γ y) =
        CommonPrymVariation.form fullBaseIndex b x y :=
  compactMove_flat hcover hmono walks

end HodgeLean.Foundations.Program.G34Native.CompactMovePairing

#print axioms HodgeLean.Foundations.Program.G34Native.CompactMovePairing.printedCommonWindow_exists_formWalk
#print axioms HodgeLean.Foundations.Program.G34Native.CompactMovePairing.compactMove_pairing
#print axioms HodgeLean.Foundations.Program.G34Native.CompactMovePairing.compactMove_flat
