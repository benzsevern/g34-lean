module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersectionDefs

public section

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (slitAmbientMark)

local notation "Base" => boundary_punctured 17
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
theorem fullBaseIntersectionFlat_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : PreservesCrossingSigns hcover hmono walks) :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (p : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      source c (L.transport p x) (L.transport p y) = source b x y := by
  let F := printedCommonWindowFamily hcover hmono
  let laws := compactMove_continuation_laws F walks
  exact CommonPrymVariation.curvePeriod_flat_of_transverseIntersection
    MarkedFullBaseGlobalSheet.centreCover (@compactMove F walks)
    laws.1 (fun p q z ↦ laws.2.1 p q z)
    (CommonPrymVariation.form fullBaseIndex)
    (fun b ↦ (Factor (fullBaseIndex b)).intersection_spec) (@hgeom)

#print axioms fullBaseIntersectionFlat_aux

set_option maxHeartbeats 400000 in
/-- The normalized form agrees with the slit marking at every positive-chart point.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`. -/
theorem fullBaseIntersectionSlit
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    let ambient := slitAmbientMark hcover hmono walks
    ∀ (b : Base) (hb : ∀ j, 0 < (b.val j).re) (x y : L.fiber b),
      (Factor (select (point b hb))).intersection
        (ambient b hb x) (ambient b hb y) = source b x y := by
  intro L source ambient b hb x y
  let mark (k : PrintedCoverIndex) (e : fullBaseIndex b = k) :
      L.fiber b ≃ₗ[ℤ]
        b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k).C :=
    e ▸ (LinearEquiv.refl ℤ (L.fiber b) :
      L.fiber b ≃ₗ[ℤ]
        b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
  have eval (k : PrintedCoverIndex) (e : fullBaseIndex b = k) :
      (Factor k).intersection (mark k e x) (mark k e y) = source b x y := by
    cases e
    rfl
  exact eval (select (point b hb)) (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)

#print axioms fullBaseIntersectionSlit

set_option maxHeartbeats 400000 in
theorem fullBaseIntersectionReferenceAndSlit_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hflat :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (p : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      source c (L.transport p x) (L.transport p y) = source b x y) :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    let b₀ := boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
    let hb₀ := marked_root_plumbing_reference_pos
    let ambient := slitAmbientMark hcover hmono walks
    (∀ (b : Base) (p : Path.Homotopic.Quotient b b₀) (x y : L.fiber b),
      source b x y =
        (Factor (select (point b₀ hb₀))).intersection
          (ambient b₀ hb₀ (L.transport p x)) (ambient b₀ hb₀ (L.transport p y))) ∧
    (∀ b hb x y,
      (Factor (select (point b hb))).intersection
        (ambient b hb x) (ambient b hb y) = source b x y) := by
  intro L source b₀ hb₀ ambient
  have hslit := fullBaseIntersectionSlit hcover hmono walks
  refine ⟨?_, hslit⟩
  intro b p x y
  exact ((hslit b₀ hb₀ (L.transport p x) (L.transport p y)).trans
    (hflat b b₀ p x y)).symm

#print axioms fullBaseIntersectionReferenceAndSlit_aux

set_option maxHeartbeats 400000 in
/-- The normalized form is the pullback from the printed reference along each supplied path.
Source: `fullBaseIntersectionReferenceAndSlit_aux`. -/
theorem fullBaseIntersectionReference
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hflat :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (p : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      source c (L.transport p x) (L.transport p y) = source b x y) :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    let b₀ := boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
    let hb₀ := marked_root_plumbing_reference_pos
    let ambient := slitAmbientMark hcover hmono walks
    ∀ (b : Base) (p : Path.Homotopic.Quotient b b₀) (x y : L.fiber b),
      source b x y =
        (Factor (select (point b₀ hb₀))).intersection
          (ambient b₀ hb₀ (L.transport p x)) (ambient b₀ hb₀ (L.transport p y)) :=
  (fullBaseIntersectionReferenceAndSlit_aux hcover hmono walks hflat).1

#print axioms fullBaseIntersectionReference


end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
