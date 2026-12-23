module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlatDefs
import HodgeLean.Foundations.Program.G34Native.CommonPrymVariation

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

local notation "Base" => boundary_punctured 17

set_option maxHeartbeats 400000 in
public theorem flat_of_matchedCrossings_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : HasMatchedCrossings hcover hmono walks) :
    let L := fullBasePeriods hcover hmono walks
    let Q := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (path : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      Q c (L.transport path x) (L.transport path y) = Q b x y := by
  let D := MarkedFullBaseGlobalSheet.centreCover
  let F := printedCommonWindowFamily hcover hmono
  let actual := @compactMove F walks
  let laws := compactMove_continuation_laws F walks
  let move : ∀ {b c : Base}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C :=
    fun path ↦ (hgeom path).choose
  have hMove {b c : Base} (path : Path.Homotopic.Quotient b c) :
      b6m_H1Equiv (move path) = b6m_H1Equiv (actual path) :=
    (hgeom path).choose_spec.1
  have hid (b : Base) (z : b6m_H1 (D b).C) :
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z := by
    rw [hMove]
    exact laws.1 b z
  have hcomp {b c d : Base} (p : Path.Homotopic.Quotient b c)
      (q : Path.Homotopic.Quotient c d) (z : b6m_H1 (D b).C) :
      b6m_H1Equiv (move (p.trans q)) z =
        b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z) := by
    simp only [hMove]
    exact laws.2.1 p q z
  intro L Q b c path x y
  have hflat := CommonPrymVariation.curvePeriod_flat_of_transverseIntersection D
    (@move) hid (@hcomp) Q
    (fun b ↦ (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).intersection_spec)
    (fun p u v ↦ (hgeom p).choose_spec.2 u v) b c path x y
  let P := fun b ↦ CommonPrymVariation.periodMark (D b)
  change Q c (P c (b6m_H1Equiv (move path) ((P b).symm x)))
    (P c (b6m_H1Equiv (move path) ((P b).symm y))) = Q b x y at hflat
  change Q c (P c (b6m_H1Equiv (actual path) ((P b).symm x)))
    (P c (b6m_H1Equiv (actual path) ((P b).symm y))) = Q b x y
  simpa only [hMove] using hflat

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat
