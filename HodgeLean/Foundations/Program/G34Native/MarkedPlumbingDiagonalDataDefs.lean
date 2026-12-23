module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers
public import HodgeLean.Foundations.Program.G34Native.GeometricPrymFamilyOfCovers

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Chart" e => smoothing_power_neighborhood marked_plumbing_neighborhood e

namespace MarkedPlumbingDiagonalDataDefs

/-- The existing slit index takes its reference point to the printed base.
Source: `marked_plumbing_slit_indices`. -/
theorem slitBaseIndex (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    markedPlumbingSlitIndex e he (markedPlumbingSlitReference e he) = printedCoverBase :=
  marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    markedPlumbingSlitIndex e he (markedPlumbingSlitReference e he) = printedCoverBase :=
  slitBaseIndex e he

end MarkedPlumbingDiagonalDataDefs

/-- The primitive factors of the actual transported compact covers over the positive slit.
Source: G34 v1.5, Proposition 3.1 and Lemma 3.3;
`markedPlumbingTransportedFamily_marking` and `geometricPrymFamilyOfIndexedCovers`. -/
def markedPlumbingTransportedPrymFamily (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    GeometricPrymFamily PrintedReflectionGroup printedMatrix :=
  geometricPrymFamilyOfIndexedCovers (markedPlumbingSlitReference e he)
    (markedPlumbingSlitIndex e he) (MarkedPlumbingDiagonalDataDefs.slitBaseIndex e he)
    (markedPlumbingTransportedFamily e he) (fun t ↦
      ((markedPlumbingTransportedFamily_marking e he).2.1 t).symm.trans
        (markedPrintedCover_marking (markedPlumbingSlitIndex e he t)).1)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : marked_smoothing_domain (Chart e)) :
    (markedPlumbingTransportedPrymFamily e he).cover t =
      markedPlumbingTransportedFamily e he t :=
  rfl

/-- The comparison-data type for the transported Pryms on their own slit chart.
Source: G34 v1.5, Proposition 3.1 and Lemma 8.2; `MarkedDiagonalIntegralDataOf`. -/
abbrev MarkedPlumbingDiagonalIntegralData (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :=
  MarkedDiagonalIntegralDataOf (markedPlumbingTransportedPrymFamily e he).toPrymFamily
    (Chart e) id

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (D : MarkedPlumbingDiagonalIntegralData e he) : 0 < D.radius :=
  D.radius_pos

end HodgeLean.Foundations.Program.G34Native
