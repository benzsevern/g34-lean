module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonalDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplitDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredRoute

open MarkedFullBasePrymTransport (periods filtration form integralAssembly)
open MarkedPrintedUnitSlit (point select)
open MarkedActualDiagonal (actualD)
open MarkedPhiPoweredTransportSplit (rootData)
open MarkedReferencePrymEndpoint (boundaryAnchor)
open MarkedFullBaseGlobalSheet (referenceParameter)

local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
theorem actualD_powered_route_anchor_aux
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y)) :
    boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter := by
  exact MarkedPhiPoweredTransportSplit.integralData_anchor hcover hmono walks hT1_12
    (MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration hcover hmono walks hT1_12) hT3

#print axioms actualD_powered_route_anchor_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredRoute
