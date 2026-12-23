module

public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonal

open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedPrintedUnitSlit (point select)

local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "H" => periods hcover hmono walks
local notation "Fil" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H Fil Q)

set_option hygiene false in
local notation "VHS" => b2b_vhs (Fin 17 → ℂ) H Fil Q hT1_12

set_option hygiene false in
local notation "slitFiltration" =>
  MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration
    hcover hmono walks hT1_12

variable
    (hT3 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (VHS).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))

set_option maxHeartbeats 400000 in
/-- The diagonal Prym datum assembled from the printed family's saturated periods and slit comparison.
Source: G34 v1.5, §8.2, Lemma 8.3 (checked against source). -/
abbrev actualD : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select :=
  (integralData hcover hmono walks hT1_12 slitFiltration hT3).val

example :
    (actualD hT1_12 hT3).radius = markedRootPlumbingRadius :=
  (integralData hcover hmono walks hT1_12 slitFiltration hT3).property

#print axioms actualD

end HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonal
