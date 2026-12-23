module

public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.PrymCohomology

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (periods saturationMark)

theorem prymCohomology_iso_apply_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (α : (geoCohomology hcover hmono walks).fiber b)
    (x : (periods hcover hmono walks).fiber b) :
    prymCohomologyMap hcover hmono walks b (prymCohomologyMk hcover hmono walks b α) x =
      HodgeLean.Foundations.Library.Topology.h1DualMark
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) α
        ((CommonPrymVariation.periodMark (MarkedFullBaseGlobalSheet.centreCover b)).symm
          (saturationMark hcover hmono walks b x : (fullBasePeriods hcover hmono walks).fiber b)) := by
  rfl

theorem prymCohomology_iso_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    (∀ b, Function.Bijective (prymCohomologyMap hcover hmono walks b)) ∧
    ∀ {b b' : boundary_punctured 17} (γ : Path.Homotopic.Quotient b b')
      (y : (prymCohomology hcover hmono walks).fiber b),
      (b2b_dualLocalSystem (periods hcover hmono walks)).transport γ
          (prymCohomologyMap hcover hmono walks b y) =
        prymCohomologyMap hcover hmono walks b' ((prymCohomology hcover hmono walks).transport γ y) := by
  exact dualRestriction_quotientIso_comp (fullBasePeriods hcover hmono walks)
    (periods hcover hmono walks) (MarkedFullBasePrymDualRestriction.prymInclusion hcover hmono walks)
    (fun γ x => (MarkedFullBasePrymDualRestriction.prymInclusion_joint hcover hmono walks).1 γ x)
    (MarkedFullBasePrymDualRestriction.prymInclusion_joint hcover hmono walks).2
    (geoCohomology hcover hmono walks) (geoDualMark hcover hmono walks)
    (fun γ α => geoDualMark_transport hcover hmono walks γ α)

#print axioms prymCohomology_iso_apply_aux
#print axioms prymCohomology_iso_aux

end HodgeLean.Foundations.Program.G34Native.PrymCohomology
