module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cRealLoops

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

local notation "Base" => boundary_punctured 17
local notation "D" => MarkedFullBaseGlobalSheet.centreCover

/-- Pathwise matched crossings for representatives of the actual compact continuation on integral homology.
Source: `compactMove_continuation_laws` and `b6m_regular_matched_transverse_representatives`. -/
@[expose] public def HasMatchedCrossings
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) : Prop :=
    ∀ {b c : Base} (path : Path.Homotopic.Quotient b c),
      ∃ move : (D b).C ≃ₜ (D c).C,
        b6m_H1Equiv move =
          b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) ∧
        ∀ u v : b6m_H1 (D b).C,
          ∃ (α β : b3_SmoothLoop ℂ (D b).C) (α' β' : b3_SmoothLoop ℂ (D c).C),
            b6m_loopClass (D b).C α = u ∧
            b6m_loopClass (D b).C β = v ∧
            (∀ t : ℝ, move (α.1 t) = α'.1 t) ∧
            (∀ t : ℝ, move (β.1 t) = β'.1 t) ∧
            b3_Transverse ℂ α β ∧
            (∀ s t : ℝ, α.1 s = β.1 t →
              MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) ∧
              ∀ a d : ℂ, SignType.sign (b3_orient ℂ
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) a)
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) move (α.1 s) d)) =
                  SignType.sign (b3_orient ℂ a d))

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : HasMatchedCrossings hcover hmono walks)
    {b c : Base} (path : Path.Homotopic.Quotient b c) :
    ∃ move : (D b).C ≃ₜ (D c).C,
      b6m_H1Equiv move =
        b6m_H1Equiv (compactMove (printedCommonWindowFamily hcover hmono) walks path) ∧
      ∀ u v : b6m_H1 (D b).C,
        ∃ α β : b3_SmoothLoop ℂ (D b).C,
          b6m_loopClass (D b).C α = u ∧
          b6m_loopClass (D b).C β = v ∧
          b3_Transverse ℂ α β := by
  obtain ⟨move, hH1, hcross⟩ := h path
  refine ⟨move, hH1, fun u v ↦ ?_⟩
  obtain ⟨α, β, _, _, hα, hβ, _, _, htr, _⟩ := hcross u v
  exact ⟨α, β, hα, hβ, htr⟩

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat
