module

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsDefs
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! Targets of unit 2 of the cellular-to-period link: the lifted arc `f_t(1)` of explicit Appendix A
cells starts at the start sheet and lies over the base arc `A.base.arc t`, both as a map into the
compact surface and as a lift through the punctured covering. Both bodies are one step from the
fields of `AppendixCells` and `PeripheralBaseCells`. Source: G34 v1.5, §7, Proposition 7.1 Step 3
(TeX line 395), Lemma 7.2 and its proof (lines 402–440), and Appendix A (from line 650), checked
against source. The lifted regular arcs are the chosen lifts of the joining arcs in the cellular
readout.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixCellsArcLiftProofs

local notation "C₀" => markedPrintedCover printedCoverBase

/-- The lifted arc `f_t(1)` starts at the start sheet and projects onto the base arc `t`.
Body from `hg8_DeltaMap.ends` (`hg2_src` of `f_t(1)` is the vertex `Sum.inl 1`),
`AppendixCells.starts`, `AppendixCells.projects` (the base label of `f_t(1)` under
`edgeSheetEquiv` is `f_t`) and `PeripheralBaseCells.arc_projection`. -/
theorem appendix_cells_arc_lift_aux (A : AppendixCells) (t : Fin 20) :
    A.cells.edge (Sum.inr (Sum.inl (t, 1))) 0 =
        ((A.sheet : (C₀).puncturedSurface) : (C₀).C) ∧
      ∀ s : unitInterval, (C₀).map (A.cells.edge (Sum.inr (Sum.inl (t, 1))) s) =
        ((A.base.arc t).toContinuousMap.toFun s : OnePoint ℂ) :=
  ⟨(A.cells.ends _).1.trans A.starts,
    fun s ↦ (A.projects _ s).trans (A.base.arc_projection t s).symm⟩

/-- The lifted arc `f_t(1)` is a lift of the base arc `t` through the punctured covering
`(C₀).puncturedMap`, starting at the start sheet. Body from `appendix_cells_arc_lift_aux`: the
edge lies over the arc, which avoids the branch values, so it stays in the punctured surface. -/
theorem appendix_cells_arc_lift_punctured_aux (A : AppendixCells) (t : Fin 20) :
    ∃ L : Path
        (A.sheet : (C₀).puncturedSurface)
        (((C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
          (Path.Homotopic.Quotient.mk (A.base.arc t)) A.sheet) :
          (C₀).puncturedSurface),
      (∀ s : unitInterval, (L s : (C₀).C) =
        A.cells.edge (Sum.inr (Sum.inl (t, 1))) s) ∧
      ∀ s : unitInterval, (C₀).puncturedMap (L s) =
        (A.base.arc t).toContinuousMap.toFun s := by
  obtain ⟨h0, hs⟩ := appendix_cells_arc_lift_aux A t
  have hmem (s : unitInterval) :
      A.cells.edge (Sum.inr (Sum.inl (t, 1))) s ∈ (C₀).puncturedSurface := by
    change (C₀).map (A.cells.edge (Sum.inr (Sum.inl (t, 1))) s) ∈ (C₀).puncturedBase
    rw [hs s]
    exact ((A.base.arc t).toContinuousMap.toFun s).2
  let L : C(unitInterval, (C₀).puncturedSurface) :=
    ⟨fun s ↦ ⟨A.cells.edge (Sum.inr (Sum.inl (t, 1))) s, hmem s⟩,
      (A.cells.edge (Sum.inr (Sum.inl (t, 1)))).continuous.subtype_mk _⟩
  have hstart : L 0 = (A.sheet : (C₀).puncturedSurface) := Subtype.ext h0
  have hproj (s : unitInterval) :
      (C₀).puncturedMap (L s) = (A.base.arc t).toContinuousMap.toFun s :=
    Subtype.ext (hs s)
  have hend : ((C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (A.base.arc t)) A.sheet : (C₀).puncturedSurface) = L 1 :=
    (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy_eq_apply_one
      (funext hproj) hstart
  exact ⟨⟨L, hstart, hend.symm⟩, fun _ ↦ rfl, hproj⟩

#print axioms appendix_cells_arc_lift_aux
#print axioms appendix_cells_arc_lift_punctured_aux

end HodgeLean.Foundations.Program.G34Native.AppendixCellsArcLiftProofs
