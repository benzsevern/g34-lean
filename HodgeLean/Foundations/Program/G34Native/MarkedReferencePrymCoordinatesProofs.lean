module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinatesDefs

/-! Proof target for the rational reference marking. -/

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

theorem markedReferencePrymRationalCoordinates_action_aux
    (x : HQ (P).X 1) :
    markedReferencePrymRationalCoordinates ((P).W.J x) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates x := by
  let action : {T : Module.End ℚ (HQ (P).X 1) // T ∘ₗ T = (-3 : ℚ) • LinearMap.id} :=
    ⟨(P).W.J, (P).W.J_sq⟩
  let e := WithJ.equiv action
  have h : e.symm ((P).W.J x) = (QuadraticAlgebra.omega : ParabolicK) • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, equiv_omega_smul action, e.apply_symm_apply]
  change markedReferencePrymParabolicCoordinates (e.symm ((P).W.J x)) =
    (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymParabolicCoordinates (e.symm x)
  rw [h, map_smul]

theorem markedReferencePrymParabolicCoordinates_same_sheet_aux (A : MarkedReferenceAppendixCells.AppendixCells)
    (hs : HEq markedReferenceAppendixCellFamily.sheet A.sheet)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    A.coordinatesOf hv he ht = markedReferencePrymParabolicCoordinates := by
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
  exact MarkedReferenceAppendixCells.appendix_cells_coordinates_base_indep
    markedReferenceAppendixCellFamily A hs ha.1 ha.2.1 ha.2.2 hv he ht

theorem markedReferencePrymParabolicCoordinates_unit_aux (A : MarkedReferenceAppendixCells.AppendixCells)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A.coordinatesOf hv he ht x = (u : ParabolicK) • markedReferencePrymParabolicCoordinates x := by
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
  exact MarkedReferenceAppendixCells.appendix_cells_coordinates_unit
    markedReferenceAppendixCellFamily A ha.1 ha.2.1 ha.2.2 hv he ht

theorem markedReferenceAppendixCellFamily_compatible_aux :
    let A := markedReferenceAppendixCellFamily
    ∃ (hv : Function.Injective A.cells.vert)
      (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells))
      (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri),
      (∀ (g : PrintedReflectionGroup) ε,
        (⟨fun x : (C₀).C => g • x, ((C₀).holomorphic_action g).continuous⟩ :
          C((C₀).C, (C₀).C)).comp (A.cells.edge ε) = A.cells.edge (hg2_actEdge g ε)) ∧
      A.coordinatesOf hv he ht = markedReferencePrymParabolicCoordinates := by
  let A := markedReferenceAppendixCellFamily
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments A
  exact ⟨ha.1, ha.2.1, ha.2.2, A.deck, rfl⟩

#print axioms markedReferenceAppendixCellFamily_compatible_aux

end HodgeLean.Foundations.Program.G34Native
