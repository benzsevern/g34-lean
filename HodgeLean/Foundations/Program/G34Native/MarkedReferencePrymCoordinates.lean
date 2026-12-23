module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinatesProofs

/-! Compatibility of the reference Prym coordinates with the Weil action. -/

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

/-- The printed coordinates express the Weil endomorphism as multiplication by the
quadratic generator.
Source: G34 v1.5, §2.1 and Appendix A; `WithJ.equiv` and linearity over ParabolicK. -/
theorem markedReferencePrymRationalCoordinates_action
    (x : HQ (P).X 1) :
    markedReferencePrymRationalCoordinates ((P).W.J x) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates x :=
  markedReferencePrymRationalCoordinates_action_aux x

example
    (x : HQ (P).X 1) :
    markedReferencePrymRationalCoordinates ((P).W.J x) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates x :=
  markedReferencePrymRationalCoordinates_action x

/-- An explicit family starting on the reference sheet gives the reference coordinates.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`MarkedReferenceAppendixCells.appendix_cells_coordinates_base_indep`. -/
theorem markedReferencePrymParabolicCoordinates_same_sheet (A : MarkedReferenceAppendixCells.AppendixCells)
    (hs : HEq markedReferenceAppendixCellFamily.sheet A.sheet)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    A.coordinatesOf hv he ht = markedReferencePrymParabolicCoordinates :=
  markedReferencePrymParabolicCoordinates_same_sheet_aux A hs hv he ht

/-- The coordinates on any explicit Appendix family differ from the reference by one unit.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`MarkedReferenceAppendixCells.appendix_cells_coordinates_unit`. -/
theorem markedReferencePrymParabolicCoordinates_unit (A : MarkedReferenceAppendixCells.AppendixCells)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A.coordinatesOf hv he ht x = (u : ParabolicK) • markedReferencePrymParabolicCoordinates x :=
  markedReferencePrymParabolicCoordinates_unit_aux A hv he ht

/-- The chosen Appendix family has the attachments and deck action of the reference
cellular comparison, with exact equality of coordinates.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A. -/
theorem markedReferenceAppendixCellFamily_compatible :
    let A := markedReferenceAppendixCellFamily
    ∃ (hv : Function.Injective A.cells.vert)
      (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells))
      (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri),
      (∀ (g : PrintedReflectionGroup) ε,
        (⟨fun x : (C₀).C => g • x, ((C₀).holomorphic_action g).continuous⟩ :
          C((C₀).C, (C₀).C)).comp (A.cells.edge ε) = A.cells.edge (hg2_actEdge g ε)) ∧
      A.coordinatesOf hv he ht = markedReferencePrymParabolicCoordinates :=
  markedReferenceAppendixCellFamily_compatible_aux

example : Function.Injective markedReferenceAppendixCellFamily.cells.vert := by
  obtain ⟨hv, _, _, _, _⟩ := markedReferenceAppendixCellFamily_compatible
  exact hv

#print axioms markedReferenceAppendixCellFamily_compatible

end HodgeLean.Foundations.Program.G34Native
