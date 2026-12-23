module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointProofs

/-! Implications from matching the marked slit, chart realization on its interior
overlap, and period data at the two ends to endpoint Prym comparison. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.WeilHermitian
open scoped UpperHalfPlane TensorProduct
open Set
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Library.Families
namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)

local notation "e" => markedRootPlumbingExponent
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "B(" a ")" => (GeometricPrymFamily.factor Geo a)

set_option maxHeartbeats 400000 in
/-- Transport the reference slit presentation to the actual selected covers
along the normalized two-endpoint motion.
Source: `NielsenCoverIndex.suppliedCover`, `markedRootPlumbingSelector` and
Hatcher, Algebraic Topology, §1.3. -/
theorem marked_reference_prym_based_match
    (D : Data) : MatchingMonodromy D :=
  marked_reference_prym_based_match_aux D

set_option maxHeartbeats 400000 in
example
    (D : Data) : MatchingMonodromy D :=
  marked_reference_prym_based_match D

set_option maxHeartbeats 400000 in
/-- Read the same rational comparison using compact chart continuation and the
signed slit comparison on their interior overlap.
Source: `chartWalk_homotopy_invariant`, `compactMove_continuation_laws`
and `retainedCoverPeriodMark`. -/
theorem marked_reference_prym_compact_overlap
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    continuedComparison hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk =
      comparison D₁ h₁ :=
  marked_reference_prym_compact_overlap_aux hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    continuedComparison hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk =
      comparison D₁ h₁ :=
  marked_reference_prym_compact_overlap hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk

set_option maxHeartbeats 400000 in
/-- Pass the saturated period filtration and original intersection equations
through the character comparison to the polarized Hodge binder.
Source: `sixfold_markedHodgeOne`, `sixfold_markedDualForm` and
`MarkedReferencePrymMotion.transport_quadratic`. -/
theorem marked_reference_prym_hodge_of_periods
    (D : Data) (h : MatchingMonodromy D)
    (hF : (B(printedCoverBase)).filtration (C(printedCoverBase)) =
      ((B(index D)).filtration (C(index D))).comap
        (b2_cplxMap (factorPeriodMark D h).toAddMonoidHom))
    (hQ : ∀ x y : (B(printedCoverBase)).lattice (C(printedCoverBase)),
      (B(printedCoverBase)).intersection x.val y.val =
        (B(index D)).intersection (factorPeriodMark D h x).val (factorPeriodMark D h y).val) :
    MarkedReferencePrymHodge D (comparison D h) :=
  marked_reference_prym_hodge_of_periods_aux D h hF hQ

set_option maxHeartbeats 400000 in
example
    (D : Data) (h : MatchingMonodromy D)
    (hF : (B(printedCoverBase)).filtration (C(printedCoverBase)) =
      ((B(index D)).filtration (C(index D))).comap
        (b2_cplxMap (factorPeriodMark D h).toAddMonoidHom))
    (hQ : ∀ x y : (B(printedCoverBase)).lattice (C(printedCoverBase)),
      (B(printedCoverBase)).intersection x.val y.val =
        (B(index D)).intersection (factorPeriodMark D h x).val (factorPeriodMark D h y).val) :
    MarkedReferencePrymHodge D (comparison D h) :=
  marked_reference_prym_hodge_of_periods D h hF hQ

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
