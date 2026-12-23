module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinates
public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs
public import HodgeLean.Foundations.Program.UniversalFamilyCoverDefs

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

/-- Polarized Hodge compatibility of a specified rational isomorphism from the
actual anchor Prym to the printed Prym.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `MarkedDiagonalIntegralDataOf`. -/
def MarkedReferencePrymHodge
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (T : HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1) : Prop :=
  (b60c_F A(D, s)).map (T.toLinearMap.baseChange ℂ) = b60c_F P ∧
    (∀ x, T (A(D, s).W.J x) = (P).W.J (T x)) ∧
    (∀ x y,
      polarizationForm (torusCohomology_cupProductOf A(D, s).X) ((F).nondegenerate i₀(D, s)) x y =
        polarizationForm (torusCohomology_cupProductOf (P).X) ((F).nondegenerate printedCoverBase)
          (T x) (T y))

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (T : HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1)
    (hprym : MarkedReferencePrymHodge D T) (x : HQ A(D, s).X 1) :
    T (A(D, s).W.J x) = (P).W.J (T x) :=
  hprym.2.1 x

/-- Construct the rational comparison from path transport when the chart has a
positive endpoint selecting the printed Prym.
Source: `MarkedDiagonalIntegralDataOf.compare` and rational local-system transport. -/
def markedReferencePrymComparisonOfPath
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    {c : boundary_punctured 17} (hc : ∀ j, 0 < (c.val j).re)
    (hprinted : s ⟨_, D.chart_mem c hc⟩ = printedCoverBase)
    (path : Path.Homotopic.Quotient b₀(D) c) :
    HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1 :=
  ((D.compare b₀(D) D.reference_pos).symm.trans (D.variation.L.transport path)).trans
    (hprinted ▸ D.compare c hc)

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    {c : boundary_punctured 17} (hc : ∀ j, 0 < (c.val j).re)
    (hprinted : s ⟨_, D.chart_mem c hc⟩ = printedCoverBase)
    (path : Path.Homotopic.Quotient b₀(D) c) :
    HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1 :=
  markedReferencePrymComparisonOfPath D hc hprinted path

end HodgeLean.Foundations.Program.G34Native
