module
-- shake: keep-all

public import Mathlib.LinearAlgebra.Matrix.Rank
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex

/-- Local frames of the actual complex period kernel in compact continuation coordinates.
Source: `printedCommonWindowFamily`, `fullBasePeriods` and `b3_periodF`. -/
def HasLocalPeriodKernelFrames : Prop :=
  ∀ c : boundary_punctured 17,
    ∃ (U : Set (boundary_punctured 17)) (hU : IsSimplyConnected U) (hc : c ∈ U),
      IsOpen U ∧ U ⊆ printedCommonWindow c ∧
      ∃ (r : ℕ) (v : Fin r → boundary_punctured 17 → (L).cFiber c),
        (∀ i, b2_IsHolomorphicOn (Fin 17 → ℂ) (v i) U) ∧
        ∀ b (hb : b ∈ U),
          LinearIndependent ℂ (fun i ↦ v i b) ∧
          Submodule.span ℂ (Set.range fun i ↦ v i b) =
            (LinearMap.ker (b3_cplxPeriod ℂ
              (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)).map
              ((L).flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩).toLinearMap

example (hframes : HasLocalPeriodKernelFrames hcover hmono walks)
    (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ IsOpen U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, hc, hUo, hsub, _⟩ := hframes c
  exact ⟨U, hc, hUo, hsub⟩

/-- Local holomorphic matrices in the printed marking with constant rank and the specified kernel.
Source: Griffiths, *Periods of integrals on algebraic manifolds II*, §1, and `b3_periodF`. -/
def HasLocalPeriodKernelMatrices : Prop :=
  ∀ c : boundary_punctured 17,
    ∃ (U : Set (boundary_punctured 17)) (hU : IsSimplyConnected U)
      (hc : c ∈ U), IsOpen U ∧ U ⊆ printedCommonWindow c ∧
      ∃ (m r : ℕ)
        (M : boundary_punctured 17 →
          Matrix (Fin m) (Fin (Module.finrank ℂ ((L).cFiber c))) ℂ),
        (∀ i j, b2_IsHolomorphicOn (Fin 17 → ℂ) (fun b ↦ M b i j) U) ∧
        ∀ b (hb : b ∈ U), (M b).rank = r ∧
          (LinearMap.ker (M b).mulVecLin).comap
              (b2_coord ((L).cFiber c)).toLinearMap =
            (FL b).map ((L).flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩).toLinearMap

example (hmat : HasLocalPeriodKernelMatrices hcover hmono walks) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ IsOpen U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, hc, hUo, hsub, _⟩ := hmat c
  exact ⟨U, hc, hUo, hsub⟩

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic
