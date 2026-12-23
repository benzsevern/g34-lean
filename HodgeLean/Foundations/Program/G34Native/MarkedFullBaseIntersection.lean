module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersectionProofs

/-! Implication from crossing-sign preservation for the printed compact continuation
to transport of the integral intersection pairing from the reference and its slit comparison. -/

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
/-- Compact continuation preserves the integral intersection form on every fibre.
Source: `CommonPrymVariation.curvePeriod_flat_of_transverseIntersection` and `CurveFactorData.intersection_spec`. -/
public theorem fullBaseIntersectionFlat
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : PreservesCrossingSigns hcover hmono walks) :
    let L := fullBasePeriods hcover hmono walks
    let source := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (p : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      source c (L.transport p x) (L.transport p y) = source b x y :=
  fullBaseIntersectionFlat_aux hcover hmono walks hgeom

example := @fullBaseIntersectionFlat

#print axioms fullBaseIntersectionFlat

set_option maxHeartbeats 400000 in
/-- The full-base form is transported from the printed reference and agrees with each slit marking.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit` and `MarkedFullBasePrymTransport.slitAmbientMark`. -/
public theorem fullBaseIntersectionReferenceAndSlit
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
        (ambient b hb x) (ambient b hb y) = source b x y) :=
  fullBaseIntersectionReferenceAndSlit_aux hcover hmono walks hflat

example := @fullBaseIntersectionReferenceAndSlit

#print axioms fullBaseIntersectionReferenceAndSlit


end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
