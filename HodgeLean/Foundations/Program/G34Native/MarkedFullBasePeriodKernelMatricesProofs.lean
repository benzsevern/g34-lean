module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatricesDefs
public import HodgeLean.Foundations.Program.CurveJacobian
public import HodgeLean.Foundations.Program.CurveJacobianAPeriods
public import HodgeLean.Foundations.Program.RelativeTorusKernel

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex

theorem full_base_filtration_half_rank_aux (b : boundary_punctured 17) :
    2 * Module.finrank ℂ (FL b) = Module.finrank ℂ ((L).cFiber b) := by
  haveI := b3_periodLattice_finite (E := ℂ)
    (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) (Module.finrank_self ℂ)
  haveI := b3_periodLattice_free (E := ℂ)
    (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
  have h : 2 * Module.finrank ℂ ((ℂ ⊗[ℤ] b3_periodLattice ℂ
        (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) ⧸ FL b) =
      Module.finrank ℤ
        (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) :=
    b2_two_mul_finrank (FL b) (b3_isWeightOne (Module.finrank_self ℂ))
  have hq : Module.finrank ℂ ((ℂ ⊗[ℤ] b3_periodLattice ℂ
        (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) ⧸ FL b) +
      Module.finrank ℂ (FL b) = Module.finrank ℂ (ℂ ⊗[ℤ] b3_periodLattice ℂ
        (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) :=
    Submodule.finrank_quotient_add_finrank (FL b)
  have hH : Module.finrank ℂ (ℂ ⊗[ℤ] b3_periodLattice ℂ
        (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) =
      Module.finrank ℤ
        (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) :=
    Module.finrank_baseChange
  have hc : Module.finrank ℂ ((L).cFiber b) = Module.finrank ℂ (ℂ ⊗[ℤ] b3_periodLattice ℂ
        (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C) := rfl
  omega

theorem full_base_period_functionals_of_forms_aux
    (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks) :
    LocalPeriodKernelMatrices.HasLocalHolomorphicPeriodFunctionals (Fin 17 → ℂ) L FL
      printedCommonWindow := by
  intro c
  obtain ⟨U, hU, hc, hUo, hW, g, ω, hspan, hhol⟩ := hforms c
  refine ⟨U, hU, hc, hUo, hW, g, fun k b ↦ LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (ω k b) ∘ₗ
    b3_cplxPeriod ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C,
    fun k v ↦ hhol k v, ?_⟩
  intro b _hb
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval]
  change _ ↔ b3_cplxPeriod ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C x = 0
  constructor
  · intro h
    let f := b3A_toDual ⟨b3_cplxPeriod ℂ (markedPrintedGeometricPrymFamily.cover
      (fullBaseIndex b)).C x, b3A_cplxPeriod_mem_linearDual x⟩
    have hf : f = 0 := LinearMap.ext_on_range (hspan b _hb) h
    exact funext fun θ ↦ LinearMap.congr_fun hf θ
  · intro h k
    exact congrFun h (ω k b)

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices
