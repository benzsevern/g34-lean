module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualAppendixPin
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarization

/-! # FM-5a at the chosen pins: the endpoint comparison preserves the polarization

`endpointComparison_polarization` is the named statement of unit FM-5a, read at the chosen slit
datum. It is an implication from `MarkedReferencePrymEndpoint.endpointLift_intersection` (
degree `+1` of the compact endpoint lift) through the functoriality lemma (with body)
`MarkedReferencePrymMotion.transport_polarization_of_intersection`. Consumer: FM-5c
(`CellsReadsSlitForm` for `jointAppendixCells`) and the `hQ` slot of the `hprym` binder. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualAppendixPin

open MarkedReferencePrymEndpoint (index marked_reference_prym_based_match)
open G34ActualPins (slitComparison)

local notation "SD" => MarkedPhiPoweredTransportSplit.rootData slitComparison.data
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

set_option maxHeartbeats 400000 in
/-- FM-5a: the endpoint comparison of the chosen pin carries the polarization of the selected
fibre to that of the base fibre (scale `1`).
Source: `MarkedReferencePrymEndpoint.comparison_polarization`; G34 v1.5
(weil-qsqrt3-v1.5.tex), §3.2, Definition 3.2 and §6, proof of Theorem 6.2 (checked against
source). -/
theorem endpointComparison_polarization (x y : HQ ((Prym).fiber (index SD)).X 1) :
    polarizationForm (torusCohomology_cupProductOf ((Prym).fiber (index SD)).X)
        ((Prym).nondegenerate (index SD)) x y =
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
        ((Prym).nondegenerate printedCoverBase) (endpointComparison x) (endpointComparison y) :=
  MarkedReferencePrymEndpoint.comparison_polarization SD (marked_reference_prym_based_match SD) x y

set_option maxHeartbeats 400000 in
/-- The same law read through the chosen Appendix A pin `appendixCells`.
Source: `endpointComparison_polarization` and `appendixCells_endpointComparison`. -/
theorem appendixCells_endpointComparison_polarization (x y : HQ ((Prym).fiber (index SD)).X 1) :
    polarizationForm (torusCohomology_cupProductOf ((Prym).fiber (index SD)).X)
        ((Prym).nondegenerate (index SD)) x y =
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
        ((Prym).nondegenerate printedCoverBase)
        (appendixCells.endpointComparison x) (appendixCells.endpointComparison y) :=
  endpointComparison_polarization x y

example (x : HQ ((Prym).fiber (index SD)).X 1) :
    polarizationForm (torusCohomology_cupProductOf ((Prym).fiber (index SD)).X)
        ((Prym).nondegenerate (index SD)) x x =
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
        ((Prym).nondegenerate printedCoverBase) (endpointComparison x) (endpointComparison x) :=
  endpointComparison_polarization x x

#print axioms endpointComparison_polarization

end HodgeLean.Foundations.Program.G34Native.G34ActualAppendixPin
