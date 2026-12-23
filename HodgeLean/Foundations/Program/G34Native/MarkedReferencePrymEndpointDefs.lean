module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymHodge
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.CompactChartContinuationConsumer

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
open MarkedFullBaseGlobalSheet (centreCover centreIndex)
open MarkedReferencePrymMotion (path ambient move sphere factorMark transport)

local notation "e" => markedRootPlumbingExponent
local notation "Slit" => marked_smoothing_domain (markedRootPlumbingChart e)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "C₀" => (GeometricPrymFamily.cover Geo printedCoverBase)
local notation "P" => (g34h_PrymFamily.fiber F printedCoverBase)
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

/-- Slit coordinate of the diagonal anchor.
Source: `MarkedDiagonalIntegralData.chart_mem`. -/
def anchor (D : Data) : Slit :=
  ⟨_, D.chart_mem (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos⟩

example (D : Data) (j : Fin 17) :
    (anchor D).val j = (D.radius : ℂ) * (boundary_cover 17 (fun _ ↦ D.reference)).val j := rfl

/-- Literal printed-family selector at the diagonal anchor.
Source: `markedRootPlumbingSelector`. -/
abbrev index (D : Data) := markedRootPlumbingSelector e (anchor D)

example (D : Data) : index D = markedRootPlumbingSelector e (anchor D) := rfl

/-- Read the ordered branch values on the selected compact curve.
Source: `markedPrintedCover_marking`. -/
theorem branch_cover (t : Slit) :
    ((Geo).cover (markedRootPlumbingSelector e t)).branch = markedPlumbingBaseBranches e t :=
  (markedPrintedCover_marking (markedRootPlumbingSelector e t)).2

set_option maxHeartbeats 400000 in
/-- Restrict the one ambient motion to the actual punctured covers.
Source: `MarkedReferencePrymMotion.ambient` and `BranchConfigurationChart.ofAmbient`. -/
def puncturedMove (t : Slit) : (C₀).puncturedBase ≃ₜ ((Geo).cover (markedRootPlumbingSelector e t)).puncturedBase := by
  have h₀ : (C₀).branch = markedPlumbingBaseBranches e (markedPlumbingBaseReference e) :=
    (congrArg (fun i : PrintedCoverIndex ↦ ((Geo).cover i).branch)
      (marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property)).symm.trans
      (branch_cover _)
  let T := BranchConfigurationChart.ofAmbient (ambient e).val
    (ambient e).property.1 (ambient e).property.2.1 (ambient e).property.2.2
  let c (u v : Fin 20 → OnePoint ℂ) (h : u = v) : ↥(Set.range u)ᶜ ≃ₜ ↥(Set.range v)ᶜ :=
    Homeomorph.setCongr (congrArg (fun a : Fin 20 → OnePoint ℂ ↦ (Set.range a)ᶜ) h)
  exact (c _ _ h₀).trans ((T.move t).trans (c _ _ (branch_cover t).symm))

set_option maxHeartbeats 400000 in
/-- Read the ambient move on the underlying sphere.
Source: `BranchConfigurationChart.ofAmbient`. -/
theorem puncturedMove_val (t : Slit) (y : (C₀).puncturedBase) :
    (puncturedMove t y).val = move e t y.val := rfl

/-- A common reference slit presentation and matching labels along the whole two-endpoint path.
Source: `markedPrintedGeometricPrymFamily_slit_presentation` and
`MarkedReferencePrymMotion.path`. -/
def MatchingMonodromy (D : Data) : Prop :=
  let p := path e (anchor D)
  ∃ (y : (C₀).puncturedBase) (x : (C₀).puncturedMap ⁻¹' {y})
    (γ : Fin 20 → FundamentalGroup (C₀).puncturedBase y),
    (List.ofFn γ).prod = 1 ∧
    (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup (C₀).puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
    MarkedCoverSlitPresentation.ReferenceSlits (Set.range (C₀).branch) y γ ∧
    ∀ u : unitInterval,
      let t := p u
      let C := (Geo).cover (markedRootPlumbingSelector e t)
      let m := puncturedMove t
      ∃ z : C.puncturedMap ⁻¹' {m y}, ∀ j,
        (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite z
            (FundamentalGroup.map ⟨m, m.continuous⟩ y (γ j))

example (D : Data) (h : MatchingMonodromy D) :
    ∃ y : (C₀).puncturedBase, Nonempty ((C₀).puncturedMap ⁻¹' {y}) := by
  obtain ⟨y, x, _⟩ := h
  exact ⟨y, ⟨x⟩⟩

set_option maxHeartbeats 400000 in
/-- Build the compact lift using the terminal parameter of the common based presentation.
Source: `comparison_over_chart` and `compactCoverMove`. -/
def endpointLift (D : Data) (h : MatchingMonodromy D) :
    {E : (C₀).C ≃ₜ ((Geo).cover (index D)).C //
      (∀ x, ((Geo).cover (index D)).map (E x) = sphere e (anchor D, x)) ∧
      ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x} := by
  let C := (Geo).cover (index D)
  have he : ∃ A : (C₀).puncturedSurface ≃ₜ C.puncturedSurface,
      (∀ u, C.puncturedMap (A u) = puncturedMove (anchor D) ((C₀).puncturedMap u)) ∧
      ∀ g : PrintedReflectionGroup, ∀ u, A (g • u) = g • A u := by
    obtain ⟨y, x, γ, hp, hu, _, hm⟩ := h
    let MatchesAt (t : Slit) : Prop :=
      let K := (Geo).cover (markedRootPlumbingSelector e t)
      let m := puncturedMove t
      ∃ z : K.puncturedMap ⁻¹' {m y}, ∀ j,
        (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          K.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite z
            (FundamentalGroup.map ⟨m, m.continuous⟩ y (γ j))
    have hend : MatchesAt (path e (anchor D) 1) := hm 1
    have hanchor : MatchesAt (anchor D) := (path e (anchor D)).target ▸ hend
    obtain ⟨z, hg⟩ := hanchor
    exact MarkedPlumbingTransportComparisonProofs.comparison_over_chart
      C₀ C (puncturedMove (anchor D)) y x z γ hp hu hg
  let E := compactCoverMove C₀ C (move e (anchor D)) he.choose
    (fun z ↦ (congrArg Subtype.val (he.choose_spec.1 z)).trans
      (puncturedMove_val (anchor D) ((C₀).puncturedMap z))) he.choose_spec.2
  exact ⟨E.val, E.property.2⟩

set_option maxHeartbeats 400000 in
example (D : Data) (h : MatchingMonodromy D) (x : (C₀).C) :
    ((Geo).cover (index D)).map ((endpointLift D h).val x) = sphere e (anchor D, x) :=
  (endpointLift D h).property.1 x

/-- Restrict the terminal compact marking to saturated Prym periods.
Source: `endpointLift` and `MarkedReferencePrymMotion.factorMark`. -/
abbrev factorPeriodMark (D : Data) (h : MatchingMonodromy D) :=
  factorMark (endpointLift D h).val (endpointLift D h).property.2

set_option maxHeartbeats 400000 in
example (D : Data) (h : MatchingMonodromy D) (x : ((Geo).factor printedCoverBase).lattice C₀) :
    (factorPeriodMark D h x).val = retainedCoverPeriodMark (endpointLift D h).val x.val := rfl

/-- Pull rational characters back along the compact lift on saturated periods.
Source: `MarkedReferencePrymMotion.transport`. -/
abbrev comparison (D : Data) (h : MatchingMonodromy D) :=
  transport (endpointLift D h).val (endpointLift D h).property.2

example (D : Data) (h : MatchingMonodromy D) :
    HQ ((F).fiber (index D)).X 1 ≃ₗ[ℚ] HQ (P).X 1 :=
  comparison D h

example (t : Slit) (z : (C₀).puncturedBase) :
    (puncturedMove t z).val = move e t z.val :=
  puncturedMove_val t z

/-- Use the actual boundary parameter underlying the diagonal anchor.
Source: `MarkedDiagonalIntegralData.reference`. -/
abbrev boundaryAnchor (D : Data) := boundary_cover 17 (fun _ ↦ D.reference)

example (D : Data) (j : Fin 17) :
    (boundaryAnchor D).val j = (boundary_cover 17 (fun _ ↦ D.reference)).val j := rfl

set_option maxHeartbeats 400000 in
/-- At the standard radius the literal selector is the one used by the filled family.
Source: `MarkedFullBaseGlobalSheet.centreCover` and `markedRootPlumbingSelector`. -/
theorem centre_eq (D : Data) (hr : D.radius = markedRootPlumbingRadius) :
    centreCover (boundaryAnchor D) = (Geo).cover (index D) := by
  change (Geo).cover (centreIndex (boundaryAnchor D)) = (Geo).cover (index D)
  apply congrArg ((Geo).cover)
  apply MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreIndex_eq_slitSelector
    (boundaryAnchor D) D.reference_pos (anchor D)
  change (fun j ↦ (D.radius : ℂ) * (boundaryAnchor D).val j) =
    fun j ↦ (markedRootPlumbingRadius : ℂ) * (boundaryAnchor D).val j
  rw [hr]

/-- Compare two interior anchors via their common printed marking.
Source: `endpointLift` and `centre_eq`. -/
def interiorMove (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁) :
    (centreCover (boundaryAnchor D₀)).C ≃ₜ (centreCover (boundaryAnchor D₁)).C :=
  (centre_eq D₀ hr₀).symm ▸ (centre_eq D₁ hr₁).symm ▸
    ((endpointLift D₀ h₀).val.symm.trans (endpointLift D₁ h₁).val)

/-- A walk in the filled family realizes the signed slit comparison at interior points.
Source: `printedCommonWindowFamily`, `fibreMove` and `interiorMove`. -/
def RealizesInteriorMove
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁) : Prop :=
  let K := printedCommonWindowFamily hcover hmono
  ∃ walk : CompactChartWalk K.projection (boundaryAnchor D₀) (boundaryAnchor D₁),
    ((K.fibre (boundaryAnchor D₀)).trans (fibreMove walk)).trans
      (K.fibre (boundaryAnchor D₁)).symm = interiorMove D₀ D₁ hr₀ hr₁ h₀ h₁

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (h : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    Nonempty (CompactChartWalk (printedCommonWindowFamily hcover hmono).projection
      (boundaryAnchor D₀) (boundaryAnchor D₁)) :=
  ⟨Classical.choose h⟩

/-- Read the based path class from a realizing walk.
Source: `RealizesInteriorMove` and `pathClass`. -/
def overlapPath
    {hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection}
    {hmono : PrintedFibreMonodromyAgreement}
    {D₀ D₁ : Data} {hr₀ : D₀.radius = markedRootPlumbingRadius}
    {hr₁ : D₁.radius = markedRootPlumbingRadius}
    {h₀ : MatchingMonodromy D₀} {h₁ : MatchingMonodromy D₁}
    (h : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    Path.Homotopic.Quotient (boundaryAnchor D₀) (boundaryAnchor D₁) :=
  pathClass (Classical.choose h)

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (h : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    ∃ walk : CompactChartWalk (printedCommonWindowFamily hcover hmono).projection
      (boundaryAnchor D₀) (boundaryAnchor D₁), pathClass walk = overlapPath h :=
  ⟨Classical.choose h, rfl⟩

set_option maxHeartbeats 400000 in
/-- Start at the printed curve, pass through the first anchor, then follow compact continuation.
Source: `endpointLift`, `centre_eq` and `compactMove_continuation_laws`. -/
def continuedLift
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    {E : (C₀).C ≃ₜ ((Geo).cover (index D₁)).C //
      ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x} := by
  let K := printedCommonWindowFamily hcover hmono
  let p := overlapPath hwalk
  let Labelled (C D : GaloisCurveCover PrintedReflectionGroup 20) :=
    {E : C.C ≃ₜ D.C // ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x}
  have hk : Labelled (centreCover (boundaryAnchor D₀)) (centreCover (boundaryAnchor D₁)) :=
    ⟨compactMove K walks p, (compactMove_continuation_laws K walks).2.2 p⟩
  have hm : Labelled ((Geo).cover (index D₀)) ((Geo).cover (index D₁)) :=
    centre_eq D₀ hr₀ ▸ centre_eq D₁ hr₁ ▸ hk
  let first := endpointLift D₀ h₀
  refine ⟨first.val.trans hm.val, ?_⟩
  intro g x
  change hm.val (first.val (g • x)) = g • hm.val (first.val x)
  rw [first.property.2 g x, hm.property g (first.val x)]

/-- Read the comparison on rational characters after compact continuation.
Source: `continuedLift` and `MarkedReferencePrymMotion.transport`. -/
abbrev continuedComparison
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :=
  let E := continuedLift hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk
  transport E.val E.property

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    HQ ((F).fiber (index D₁)).X 1 ≃ₗ[ℚ] HQ (P).X 1 :=
  continuedComparison hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk

example (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁) (x : (centreCover (boundaryAnchor D₀)).C) :
    (interiorMove D₀ D₁ hr₀ hr₁ h₀ h₁).symm (interiorMove D₀ D₁ hr₀ hr₁ h₀ h₁ x) = x :=
  Homeomorph.symm_apply_apply _ _

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
