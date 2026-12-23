module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphicProofs

public import HodgeLean.Foundations.Program.RelativeTorusFlatCoordFrames

/-! Implication from local period-kernel frames to holomorphicity of the ambient Jacobian
filtration in the actual compact continuation system. Each frame is local to a printed
common window. -/

public section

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

/-- The matrix comparison gives local frames of the actual compact continuation kernel.
Source: `b63e_analytic_kernel_frame` and `HasLocalPeriodKernelMatrices`. -/
theorem full_base_period_kernel_local_frames
    (hmat : HasLocalPeriodKernelMatrices hcover hmono walks) :
    HasLocalPeriodKernelFrames hcover hmono walks :=
  full_base_period_kernel_local_frames_aux hcover hmono walks hmat

example (hmat : HasLocalPeriodKernelMatrices hcover hmono walks) :
    HasLocalPeriodKernelFrames hcover hmono walks :=
  full_base_period_kernel_local_frames hcover hmono walks hmat

/-- Pull the local kernel frames back from the reference fibre to the moving fibres.
Source: `b2_LatticeLocalSystem.IsHolomorphicSubbundle` and `b3_periodF`. -/
theorem full_base_ambient_holomorphic_of_local_frames
    (hframes : HasLocalPeriodKernelFrames hcover hmono walks) :
    (L).IsHolomorphicSubbundle (Fin 17 → ℂ) FL :=
  isHolomorphicSubbundle_of_flatCoordFrames L FL (by
    intro c
    obtain ⟨U, hU, hc, hUo, _, r, v, hv, hspan⟩ := hframes c
    exact ⟨U, hU, hc, hUo, r, v, hv, fun b hb ↦ (hspan b hb).2⟩)

example
    (hframes : HasLocalPeriodKernelFrames hcover hmono walks) :
    (L).IsHolomorphicSubbundle (Fin 17 → ℂ) FL :=
  full_base_ambient_holomorphic_of_local_frames hcover hmono walks hframes

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic
