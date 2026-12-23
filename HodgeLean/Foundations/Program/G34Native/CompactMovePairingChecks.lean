module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CompactMovePairing
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks
public import HodgeLean.Foundations.Program.G34Native.TentMoveConsumerChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks

/-! # Checks for `compactMove` preserving the pairing (Unit E4)

- Application toward Unit E5: `compactMove_flat` fills the `hflat` binder of
  `full_base_ambient_polarization_of_holomorphic_and_flat` (`hL`), whose output feeds
  `polarizedFamily_of_ambient` (`h`), with no `HasMatchedCrossings` binder; and the same chain with the
  binders `hcover` (`global_projection_isCoveringMap`) and `walks` (`printedCommonWindow_hasWalks`) filled; and
  `polarizedFamily_chain_actual`, the chain with `hcover`, `hmono` (`printed_fibre_monodromy_agreement_actual`)
  and `walks` all filled from main, so the holomorphic input `hhol` is its only hypothesis.
- Evaluation at value `1`: a pair with pairing `1` on the fibre at `b` (from unimodularity and positive rank) keeps
  pairing `1` after the compact move along any path class to `c`; and the form on `ℤ²` at the standard basis.
- Falsification: a move whose `H₁` action reverses every crossing sign (`Q (T x) (T y) = -Q x y`) changes a
  nonzero pairing value, so it fails the conclusion of `compactMove_pairing`; on every G34 fibre the pairing
  takes the value `1` (`CompactMovePairingChecks.centre_pairing_eq_one`), and a sign-reversing map exists for the
  standard symplectic form on `ℤ²` (`(a, b) ↦ (a, -b)`).
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.CompactMovePairing

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

namespace CompactMovePairingChecks

/-- The standard symplectic form on `ℤ²` takes the value `1` on the standard basis, and the reflection
`(a, b) ↦ (a, -b)` reverses its sign: such a move exists. -/
theorem plane_reflection_reverses :
    let ω : ℤ × ℤ → ℤ × ℤ → ℤ := fun x y ↦ x.1 * y.2 - x.2 * y.1
    let T : ℤ × ℤ → ℤ × ℤ := fun x ↦ (x.1, -x.2)
    ω (1, 0) (0, 1) = 1 ∧ (∀ x y, ω (T x) (T y) = -ω x y) ∧ ω (T (1, 0)) (T (0, 1)) ≠ ω (1, 0) (0, 1) := by
  intro ω T
  refine ⟨by norm_num [ω], fun x y ↦ by simp only [ω, T]; ring, by norm_num [ω, T]⟩

/-- A map that reverses the sign of a form fails to preserve it at a pair where the form takes the value `1`.
Source: `1 ≠ -1` in `ℤ`. -/
theorem sign_reversal_fails {X Y : Type} (qX : X → X → ℤ) (qY : Y → Y → ℤ) (T : X → Y)
    (hT : ∀ x y, qY (T x) (T y) = -qX x y) (hone : ∃ x y, qX x y = 1) :
    ∃ x y, qX x y = 1 ∧ qY (T x) (T y) ≠ qX x y := by
  obtain ⟨x, y, h⟩ := hone
  refine ⟨x, y, h, ?_⟩
  rw [hT, h]
  norm_num

/-- A map that preserves a form carries a pair with value `1` to a pair with value `1`.
Source: rewriting `qY (T x) (T y) = qX x y = 1`. -/
theorem value_one_preserved {X Y : Type} (qX : X → X → ℤ) (qY : Y → Y → ℤ) (T : X → Y)
    (hT : ∀ x y, qY (T x) (T y) = qX x y) (hone : ∃ x y, qX x y = 1) :
    ∃ x y, qX x y = 1 ∧ qY (T x) (T y) = 1 := by
  obtain ⟨x, y, h⟩ := hone
  exact ⟨x, y, h, (hT x y).trans h⟩

set_option maxHeartbeats 400000 in
/-- On every G34 fibre the period-marked form takes the value `1` (unimodularity and positive rank).
Source: `TentMoveConsumerChecks.pairing_eq_one_of_rank_pos` and `TentMoveConsumerChecks.fibre_rank_pos`. -/
theorem centre_pairing_eq_one (b : boundary_punctured 17) :
    ∃ x y : b6m_H1 (centreCover b).C,
      CommonPrymVariation.form fullBaseIndex b
        (CommonPrymVariation.periodMark (centreCover b) x)
        (CommonPrymVariation.periodMark (centreCover b) y) = 1 :=
  TentMoveConsumerChecks.pairing_eq_one_of_rank_pos (centreCover b)
    (CommonPrymVariation.form fullBaseIndex b)
    (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec
    (TentMoveConsumerChecks.fibre_rank_pos b)

end CompactMovePairingChecks

set_option maxHeartbeats 400000 in
/-- Application toward Unit E5: the chain `compactMove_flat → hL → h` at main's printed consumer, with no
`HasMatchedCrossings` binder. -/
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hhol : (fullBasePeriods hcover hmono walks).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration fullBaseIndex)) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) :=
  MarkedFullBasePrymTransport.polarizedFamily_of_ambient hcover hmono walks
    (MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat
      hcover hmono walks hhol (compactMove_flat hcover hmono walks))

set_option maxHeartbeats 400000 in
/-- The same chain with the binders `hcover` and `walks` filled by main's theorems; only `hmono` and the
holomorphic input remain. -/
example (hmono : PrintedFibreMonodromyAgreement)
    (hhol : (fullBasePeriods MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
      (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        hmono)).IsHolomorphicSubbundle (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex)) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (MarkedFullBasePrymTransport.periods MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono))
      (MarkedFullBasePrymTransport.filtration MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        hmono (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
          hmono))
      (MarkedFullBasePrymTransport.form MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono)) :=
  MarkedFullBasePrymTransport.polarizedFamily_of_ambient
    MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
    (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono)
    (MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat
      MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
      (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono)
      hhol (compactMove_flat MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono)))

set_option maxHeartbeats 400000 in
/-- Route E final check: the chain `compactMove_flat → full_base_ambient_polarization_of_holomorphic_and_flat →
polarizedFamily_of_ambient` with `hcover := global_projection_isCoveringMap`,
`hmono := printed_fibre_monodromy_agreement_actual` and
`walks := printedCommonWindow_hasWalks global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual`,
all from main; the holomorphic-subbundle input `hhol` is the only hypothesis.
Source: `compactMove_flat`; `MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat`;
`MarkedFullBasePrymTransport.polarizedFamily_of_ambient`; `MarkedFullBaseGlobalSheet.global_projection_isCoveringMap`;
`MarkedCompactTotal.printed_fibre_monodromy_agreement_actual`; `printedCommonWindow_hasWalks`. -/
theorem CompactMovePairingChecks.polarizedFamily_chain_actual
    (hhol : (fullBasePeriods MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
      (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration fullBaseIndex)) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (MarkedFullBasePrymTransport.periods MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
          MarkedCompactTotal.printed_fibre_monodromy_agreement_actual))
      (MarkedFullBasePrymTransport.filtration MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
          MarkedCompactTotal.printed_fibre_monodromy_agreement_actual))
      (MarkedFullBasePrymTransport.form MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
          MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)) :=
  MarkedFullBasePrymTransport.polarizedFamily_of_ambient
    MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
    (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
    (MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat
      MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
      (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
      hhol (compactMove_flat MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
        (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
          MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)))

set_option maxHeartbeats 400000 in
/-- Falsification at the conclusion of `compactMove_pairing`: the compact move does not reverse crossing
signs, so no G34 path class has a compact move whose `H₁` action reverses the sign of the form. -/
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) :
    ¬ ∀ x y : b6m_H1 (centreCover b).C,
      CommonPrymVariation.form fullBaseIndex c
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) x))
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) y)) =
        -CommonPrymVariation.form fullBaseIndex b
          (CommonPrymVariation.periodMark (centreCover b) x)
          (CommonPrymVariation.periodMark (centreCover b) y) := by
  intro hrev
  obtain ⟨x, y, _, hne⟩ := CompactMovePairingChecks.sign_reversal_fails
    (fun x y ↦ CommonPrymVariation.form fullBaseIndex b
      (CommonPrymVariation.periodMark (centreCover b) x)
      (CommonPrymVariation.periodMark (centreCover b) y))
    (fun x y ↦ CommonPrymVariation.form fullBaseIndex c
      (CommonPrymVariation.periodMark (centreCover c) x)
      (CommonPrymVariation.periodMark (centreCover c) y))
    (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path)) hrev
    (CompactMovePairingChecks.centre_pairing_eq_one b)
  exact hne (compactMove_pairing hcover hmono walks path x y)

set_option maxHeartbeats 400000 in
/-- Evaluation at value `1`: on every G34 fibre there is a pair whose period-marked pairing is `1`, computed from
unimodularity and positive rank (`centre_pairing_eq_one`, independently of `compactMove_pairing`), and along every
path class the compact move carries that pair to a pair whose pairing at the endpoint is again `1`.
Source: `CompactMovePairingChecks.centre_pairing_eq_one` and `compactMove_pairing`. -/
theorem CompactMovePairingChecks.compactMove_value_one
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) :
    ∃ x y : b6m_H1 (centreCover b).C,
      CommonPrymVariation.form fullBaseIndex b
          (CommonPrymVariation.periodMark (centreCover b) x)
          (CommonPrymVariation.periodMark (centreCover b) y) = 1 ∧
      CommonPrymVariation.form fullBaseIndex c
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) x))
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) y)) = 1 :=
  CompactMovePairingChecks.value_one_preserved (X := b6m_H1 (centreCover b).C) (Y := b6m_H1 (centreCover c).C)
    (fun x y : b6m_H1 (centreCover b).C ↦ CommonPrymVariation.form fullBaseIndex b
      (CommonPrymVariation.periodMark (centreCover b) x)
      (CommonPrymVariation.periodMark (centreCover b) y))
    (fun x y : b6m_H1 (centreCover c).C ↦ CommonPrymVariation.form fullBaseIndex c
      (CommonPrymVariation.periodMark (centreCover c) x)
      (CommonPrymVariation.periodMark (centreCover c) y))
    (b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path))
    (compactMove_pairing hcover hmono walks path)
    (CompactMovePairingChecks.centre_pairing_eq_one b)

set_option maxHeartbeats 400000 in
/-- The evaluation at value `1` with `hcover`, `hmono` and `walks` filled from main. -/
example {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) :
    ∃ x y : b6m_H1 (centreCover b).C,
      CommonPrymVariation.form fullBaseIndex b
          (CommonPrymVariation.periodMark (centreCover b) x)
          (CommonPrymVariation.periodMark (centreCover b) y) = 1 ∧
      CommonPrymVariation.form fullBaseIndex c
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily
              MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
              MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
              (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
                MarkedCompactTotal.printed_fibre_monodromy_agreement_actual) path) x))
          (CommonPrymVariation.periodMark (centreCover c)
            (b6m_H1Equiv (compactMove (printedCommonWindowFamily
              MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
              MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
              (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
                MarkedCompactTotal.printed_fibre_monodromy_agreement_actual) path) y)) = 1 :=
  CompactMovePairingChecks.compactMove_value_one MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
    (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual) path

/-- Evaluation at value `1` on `ℤ²`: the standard symplectic form at the standard basis, evaluated by the kernel. -/
example : (fun x y : ℤ × ℤ ↦ x.1 * y.2 - x.2 * y.1) (1, 0) (0, 1) = 1 := by decide

end HodgeLean.Foundations.Program.G34Native.CompactMovePairing

/-- info: 'HodgeLean.Foundations.Program.G34Native.CompactMovePairing.compactMove_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HodgeLean.Foundations.Program.G34Native.CompactMovePairing.compactMove_flat
#print axioms HodgeLean.Foundations.Program.G34Native.CompactMovePairing.CompactMovePairingChecks.polarizedFamily_chain_actual
