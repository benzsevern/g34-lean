module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatricesProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic
public import HodgeLean.Foundations.Program.LocalPeriodKernelMatrices

/-! Implication from local holomorphic frames of the Hodge bundle of the printed full-base family
(`HasLocalHolomorphicPeriodForms`) to `HasLocalPeriodKernelMatrices`, and through
`full_base_period_kernel_local_frames` to holomorphicity of the ambient Jacobian filtration.
The frames themselves (Griffiths' holomorphy of the period map for this family) stay an input. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedFullBaseAmbientHolomorphic (HasLocalPeriodKernelMatrices)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex

/-- Each fibre filtration of the printed full-base period system has half the rank of the fibre:
the period kernel of a compact connected Riemann surface is a weight-one filtration.
Source: `b2bAna_two_mul_finrank (L.fiber b) (FL b) (b3_isWeightOne (Module.finrank_self ℂ))`
(`RelativeTorusVHSAna.lean:1269`) with `Module.finrank_baseChange`, the instances coming from
`L.fiber`; Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 2.2.
Paper: weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494); base as in Lemma 8.2
(§8.1, TeX l. 475). -/
theorem full_base_filtration_half_rank (b : boundary_punctured 17) :
    2 * Module.finrank ℂ (FL b) = Module.finrank ℂ ((L).cFiber b) :=
  full_base_filtration_half_rank_aux hcover hmono walks b

/-- The period functionals `x ↦ ∫_x ω_k(b)` of a local holomorphic Hodge frame have the period
kernel as common kernel and holomorphic values on flat sections.
Source: `b3_periodF`, `b3_cplxPeriod` and `b3A_cplxPeriod_mem_linearDual`
(`CurveJacobianAPeriods.lean:47`); Voisin, *Hodge Theory I*, §10.1.2.
Paper: weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494); base as in Lemma 8.2
(§8.1, TeX l. 475). -/
theorem full_base_period_functionals_of_forms
    (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    LocalPeriodKernelMatrices.HasLocalHolomorphicPeriodFunctionals (Fin 17 → ℂ) L FL
      printedCommonWindow :=
  full_base_period_functionals_of_forms_aux hcover hmono walks hforms

/-- Local period-kernel matrices of the printed full-base family from local holomorphic Hodge
frames: the general layer `local_kernel_matrices_of_period_functionals` instantiated at
`fullBasePeriods`, `CommonPrymVariation.filtration fullBaseIndex` and the printed common windows.
Source: `local_kernel_matrices_of_period_functionals`, `full_base_filtration_half_rank` and
`full_base_period_functionals_of_forms`; Griffiths, *Periods of integrals on algebraic
manifolds I*, §1. -/
theorem full_base_period_kernel_matrices_of_forms
    (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    HasLocalPeriodKernelMatrices hcover hmono walks :=
  LocalPeriodKernelMatrices.local_kernel_matrices_of_period_functionals (Fin 17 → ℂ) L FL
    printedCommonWindow (full_base_filtration_half_rank hcover hmono walks)
    (full_base_period_functionals_of_forms hcover hmono walks hforms)

/-- The ambient Jacobian filtration is a holomorphic subbundle, by the route
`hmat → hframes → hhol`.
Source: `full_base_period_kernel_matrices_of_forms`,
`MarkedFullBaseAmbientHolomorphic.full_base_period_kernel_local_frames` and
`MarkedFullBaseAmbientHolomorphic.full_base_ambient_holomorphic_of_local_frames`. -/
theorem full_base_ambient_holomorphic_of_forms
    (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    (L).IsHolomorphicSubbundle (Fin 17 → ℂ) FL :=
  MarkedFullBaseAmbientHolomorphic.full_base_ambient_holomorphic_of_local_frames hcover hmono walks
    (MarkedFullBaseAmbientHolomorphic.full_base_period_kernel_local_frames hcover hmono walks
      (full_base_period_kernel_matrices_of_forms hcover hmono walks hforms))

example (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    HasLocalPeriodKernelMatrices hcover hmono walks :=
  full_base_period_kernel_matrices_of_forms hcover hmono walks hforms

example (b : boundary_punctured 17) :
    2 * Module.finrank ℂ (FL b) = Module.finrank ℂ ((L).cFiber b) :=
  full_base_filtration_half_rank hcover hmono walks b

example (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    LocalPeriodKernelMatrices.HasLocalHolomorphicPeriodFunctionals (Fin 17 → ℂ) L FL
      printedCommonWindow :=
  full_base_period_functionals_of_forms hcover hmono walks hforms

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices
