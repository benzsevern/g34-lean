module

public import HodgeLean.Foundations.Program.G34Native.AppendixCellsArcLiftProofs

/-!
# The lifted arcs of explicit Appendix A cells (unit 2 of the cellular-to-period link)

Two statements on the printed reference cover `C₀`, for every explicit cell datum
`A : AppendixCells` and every label `t : Fin 20`:

* `appendix_cells_arc_lift`: the lifted arc `f_t(1)` (edge `Sum.inr (Sum.inl (t, 1))` of
  `A.cells`) starts at the start sheet `A.sheet` and lies over the base arc `A.base.arc t`;
* `appendix_cells_arc_lift_punctured`: the same edge, read in the punctured surface, is a lift
  of the base arc `t` through the covering `(C₀).puncturedMap` from `A.sheet`.

These arcs are used to construct the closed lift of `arc t ⬝ (arc t')⁻¹`. The endpoint index gives
equality of the two lifted endpoints when the loop fixes the start sheet. The Checks module
constructs the `lift` and `hlift` binders of `appendix_cells_slot_reading` for that representative.

Scope: sheet `1` of an explicit `AppendixCells` for the printed reference cover. The two
implications use its start and projection equations and the monodromy of its covering.
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native

local notation "C₀" => markedPrintedCover printedCoverBase

/-- The lifted arc `f_t(1)` of explicit Appendix A cells starts at the start sheet and lies over
the base arc `t`: `A.cells.edge (f_t(1)) 0 = A.sheet` and, for every `s`,
`(C₀).map (A.cells.edge (f_t(1)) s) = (A.base.arc t).toContinuousMap.toFun s`.
Source: G34 v1.5, §7, Proposition 7.1 Step 3 (TeX line 395), Lemma 7.2 and its
proof (lines 402–440), and Appendix A (from line 650), checked against source. The
lifted regular arcs are the chosen lifts of the joining arcs in the cellular readout. -/
theorem appendix_cells_arc_lift (A : AppendixCells) (t : Fin 20) :
    A.cells.edge (Sum.inr (Sum.inl (t, 1))) 0 =
        ((A.sheet : (C₀).puncturedSurface) : (C₀).C) ∧
      ∀ s : unitInterval, (C₀).map (A.cells.edge (Sum.inr (Sum.inl (t, 1))) s) =
        ((A.base.arc t).toContinuousMap.toFun s : OnePoint ℂ) :=
  AppendixCellsArcLiftProofs.appendix_cells_arc_lift_aux A t

example (A : AppendixCells) (t : Fin 20) :
    (C₀).map (A.cells.edge (Sum.inr (Sum.inl (t, 1))) 0) = (appendixBasepoint : OnePoint ℂ) := by
  exact (appendix_cells_arc_lift A t).2 0 |>.trans
    (congrArg (fun z : (C₀).puncturedBase => (z : OnePoint ℂ)) (A.base.arc t).source)

/-- The lifted arc `f_t(1)` of explicit Appendix A cells, read in the punctured surface, lifts the
base arc `t` through the punctured covering `(C₀).puncturedMap`, starting at `A.sheet`.
Source: G34 v1.5, §7, Proposition 7.1 Step 3 (TeX line 395), Lemma 7.2 and its
proof (lines 402–440), and Appendix A (from line 650), checked against source. The
lifted regular arcs are the chosen lifts of the joining arcs in the cellular readout. -/
theorem appendix_cells_arc_lift_punctured (A : AppendixCells) (t : Fin 20) :
    ∃ L : Path
        (A.sheet : (C₀).puncturedSurface)
        (((C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
          (Path.Homotopic.Quotient.mk (A.base.arc t)) A.sheet) :
          (C₀).puncturedSurface),
      (∀ s : unitInterval, (L s : (C₀).C) =
        A.cells.edge (Sum.inr (Sum.inl (t, 1))) s) ∧
      ∀ s : unitInterval, (C₀).puncturedMap (L s) =
        (A.base.arc t).toContinuousMap.toFun s :=
  AppendixCellsArcLiftProofs.appendix_cells_arc_lift_punctured_aux A t

example (A : AppendixCells) (t : Fin 20) (s : unitInterval) :
    A.cells.edge (Sum.inr (Sum.inl (t, 1))) s ∈ (C₀).puncturedSurface := by
  obtain ⟨L, hL, -⟩ := appendix_cells_arc_lift_punctured A t
  rw [← hL s]
  exact (L s).2

#print axioms appendix_cells_arc_lift
#print axioms appendix_cells_arc_lift_punctured

end HodgeLean.Foundations.Program.G34Native
