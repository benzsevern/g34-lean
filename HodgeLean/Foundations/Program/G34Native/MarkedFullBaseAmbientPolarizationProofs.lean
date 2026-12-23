module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "H" => MarkedFullBasePrymTransport.periods hcover hmono walks
local notation "F" => MarkedFullBasePrymTransport.filtration hcover hmono walks
local notation "Q" => MarkedFullBasePrymTransport.form hcover hmono walks
local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex
local notation "QL" => CommonPrymVariation.form fullBaseIndex

theorem full_base_ambient_polarization_of_holomorphic_and_flat_aux
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ) FL)
    (hflat : ∀ (b b' : boundary_punctured 17) (γ : Path.Homotopic.Quotient b b')
      (x y : (L).fiber b), QL b' ((L).transport γ x) ((L).transport γ y) = QL b x y) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L FL QL := by
  exact ⟨hhol, hflat, fun b ↦ b3_isWeightOne (Module.finrank_self ℂ), fun b ↦
    b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ)
      (QL b) (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec⟩

/-- info: 'HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_base_ambient_polarization_of_holomorphic_and_flat_aux

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization
