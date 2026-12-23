module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymHodgeDefs

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "P" => (g34h_PrymFamily.fiber F printedCoverBase)
local notation "b₀(" D ")" => (boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralData.reference D))
local notation "i₀(" D "," s ")" => (s (Subtype.mk _ (MarkedDiagonalIntegralData.chart_mem D b₀(D) (MarkedDiagonalIntegralData.reference_pos D))))
local notation "A(" D "," s ")" => (g34h_PrymFamily.fiber F i₀(D, s))

theorem markedReferencePrym_hprym_action_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (T : HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1)
    (hprym : MarkedReferencePrymHodge D T)
    (x : HQ A(D, s).X 1) :
    markedReferencePrymRationalCoordinates (T (A(D, s).W.J x)) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates (T x) := by
  rw [hprym.2.1 x]
  exact markedReferencePrymRationalCoordinates_action (T x)

end HodgeLean.Foundations.Program.G34Native
