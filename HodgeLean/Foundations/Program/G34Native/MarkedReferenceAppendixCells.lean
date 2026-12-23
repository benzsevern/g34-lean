module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsProofs
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoClassConjugacy

/-! # Explicit Appendix A cells: presentation, existence, cell conditions, coordinates up to a unit

Implication from the Appendix A specification of the cells (`AppendixCells`, which fixes the based
classes to the powered Appendix lassos `poweredAppendixClasses` with no rebase) to the data that
`markedReferencePrymParabolicCoordinates` reads from `Classical.choose`:

0. `appendix_base_classes_presentation` (with a body): the label, orientation and product
   convention of `appendixBaseClasses` (positive lassos around `(C₀).branch j`, reversed product
   `1`, presentation); its route goes through main's `peripheral_lassos_isConj`
   (module `PeripheralLassoClassConjugacy`);
1a. `appendix_sheet_exists` (with a body): a sheet over `appendixBasepoint` with the printed root
   monodromy on `appendixBaseClasses`;
1b. `appendix_cells_of_base_sheet` (with a body): every base decomposition with those classes and
   every such sheet carry an `AppendixCells` with injective vertices and triangle cells;
1. `appendix_cells_nonempty` (with a body, through statements 0, 1a and 1b): an `AppendixCells`
   exists;
2. `appendix_cells_unique`: two `AppendixCells` with the same base decomposition and the
   same start sheet have the same lifted cells;
3. `appendix_cells_attachments` (with a body, through 1b and 2): every `AppendixCells` satisfies
   the cell conditions of `marked_selected_cover_attachments` (deck equivariance is a field);
4. `appendix_cells_lasso` (with a body, in `MarkedReferenceAppendixCellsLassos`);
5a. `appendix_cells_coordinates_central`: with the same base decomposition, the coordinates
   differ by one unit of `ParabolicK` (the start sheets differ by a central deck element, the centre
   of the printed G34 group, cyclic of order 6, acting by a scalar);
5b. `appendix_cells_coordinates_base_indep`: with the same start sheet, the coordinates are
   equal;
5. `appendix_cells_coordinates_unit` (with a body, through 1b, 5a and 5b): the coordinates read
   through two `AppendixCells` differ by one unit of `ParabolicK`.

The lasso readout through the anchor comparison (`appendix_cells_lasso`, with a body) is in
`MarkedReferenceAppendixCellsLassos`, above `MarkedReferenceMeridianCellLassosDefs`. This module
does not import `MarkedReferencePrymCoordinatesDefs`.

Not claimed: anything about the existing choose-based `markedReferencePrymParabolicCoordinates`,
which is left unchanged; the switch-over is.
-/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "C₀" => markedPrintedCover printedCoverBase

/-- The explicit based classes are positive peripheral lassos around the labelled branch points
`(C₀).branch j`, in label order, with reversed product `1`, and they present the punctured sphere
group (the hypotheses `hp`, `hu`, `hl` of `peripheral_base_cells_aux`). Positive lassos are the
inverses of the paper's clockwise loops `ℓ_j`, so the paper's relation `ℓ_1 ⋯ ℓ_r = 1` is the
reversed product here.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Section 7, the paragraph before Lemma 7.2 (TeX line 400,
standard loops with `ℓ_1 ⋯ ℓ_r = 1`) and the proof of Lemma 7.2 (TeX line 433, `ℓ_i` runs
clockwise around `p_i`), and Appendix A (the labelled tuple); the route is
`MarkedFullBaseE2Marking.reference_export_reversed_classes` (the exported classes `gamma j.rev`,
lassos around `branch j`, become `poweredAppendixClasses j`), `OrderedBranchPresentation.lassos`,
`based_presentation_reverse`, then the pull-back to `C₀` along `referenceMove` with
`branch_chart_preserves_affine_track`, `peripheral_lassos_isConj` (two positive lassos around
one puncture of a finite set have conjugate classes) and `PeripheralLasso.conjugate`. -/
theorem appendix_base_classes_presentation :
    (List.ofFn appendixBaseClasses).reverse.prod = 1 ∧
    (∀ (H : Type) [Group H] (v : Fin 20 → H), (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup (C₀).puncturedBase appendixBasepoint →* H,
        ∀ j, φ (appendixBaseClasses j) = v j) ∧
    ∀ j, ∃ L : PeripheralLasso (Set.range (C₀).branch) appendixBasepoint ((C₀).branch j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = appendixBaseClasses j :=
  appendix_base_classes_presentation_aux peripheral_lassos_isConj

/-- A sheet over the explicit basepoint reads the printed roots on the explicit classes.
Source: G34 v1.5, Proposition 7.1 and Appendix A (the printed tuple is the monodromy of the
reference cover on the Appendix lassos); `MarkedCompactFibreMonodromy.reference_appendix_label_marking`
(a sheet at infinity of the reference fibre with the printed monodromy on `poweredAppendixClasses`),
carried to the printed cover by the equivariant identification over `referenceMove`
(`markedPlumbingTransportedCompactIdentification`,
`marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy`,
`markedPlumbing_simultaneousConjugacy`); Hatcher, Algebraic Topology, §1.3 (based monodromy is
natural under isomorphisms of coverings). -/
theorem appendix_sheet_exists :
    ∃ s : (C₀).puncturedMap ⁻¹' {appendixBasepoint},
      ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j) :=
  appendix_sheet_exists_aux

example : ∃ s : (C₀).puncturedMap ⁻¹' {appendixBasepoint},
    (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
      (appendixBaseClasses 0) = MulOpposite.op ((C₀).root 0) :=
  let ⟨s, hs⟩ := appendix_sheet_exists
  ⟨s, hs 0⟩

/-- Every base decomposition with the explicit classes and every sheet over the basepoint with the
printed root monodromy carry explicit Appendix cells with that base and sheet, whose vertices are
injective and whose triangles are cells: the lift of `GaloisCurveCover.peripheral_delta`, with its
start equation and triangle projection.
Source: G34 v1.5, Proposition 7.1 and Lemma 7.2 (the cells lifted from the base decomposition);
Hatcher, Algebraic Topology, §1.3, Proposition 1.33 (lifting from a start point) and §2.1;
`GaloisCurveCover.peripheral_triangles`, `liftedDeltaMap` and `GaloisCurveCover.peripheral_delta`. -/
theorem appendix_cells_of_base_sheet
    (B : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses)
    (s : (C₀).puncturedMap ⁻¹' {appendixBasepoint})
    (hs : ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
      (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)) :
    ∃ A : AppendixCells, A.base = B ∧ A.sheet = s ∧ Function.Injective A.cells.vert ∧
      hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri :=
  appendix_cells_of_base_sheet_aux B s hs

example (A : AppendixCells) : ∃ A' : AppendixCells, A'.base = A.base ∧ A'.sheet = A.sheet :=
  let ⟨A', hb, hs, _⟩ := appendix_cells_of_base_sheet A.base A.sheet A.monodromy
  ⟨A', hb, hs⟩

/-- Explicit Appendix A cells exist.
Source: G34 v1.5, Proposition 7.1 and Appendix A; `peripheral_base_cells_aux` (base cells with
prescribed peripheral classes, fed with `appendix_base_classes_presentation`),
`appendix_sheet_exists` (the sheet) and `appendix_cells_of_base_sheet` (the lift). -/
theorem appendix_cells_nonempty : Nonempty AppendixCells :=
  appendix_cells_nonempty_aux appendix_base_classes_presentation appendix_sheet_exists
    appendix_cells_of_base_sheet

example : Nonempty AppendixCells → ∃ A : AppendixCells, A.cells = A.cells :=
  fun ⟨A⟩ ↦ ⟨A, rfl⟩

/-- The lifted cells of an explicit Appendix cell family are determined by its base decomposition
and its start sheet.
Source: G34 v1.5, Proposition 7.1 and Lemma 7.2 (the cellular cochains on the cells lifted from the
base decomposition); Hatcher, Algebraic Topology, §1.3, Proposition 1.33 (unique lifting from a
start point) and §2.1 (lifted simplices). -/
theorem appendix_cells_unique (A A' : AppendixCells) (hb : A.base = A'.base)
    (hs : HEq A.sheet A'.sheet) : HEq A.cells A'.cells :=
  appendix_cells_unique_aux A A' hb hs

example (A : AppendixCells) : HEq A.cells A.cells :=
  appendix_cells_unique A A rfl HEq.rfl

/-- Every explicit Appendix cell family satisfies the cell conditions of
`marked_selected_cover_attachments`: injective vertices, edge cells and triangle cells.
Source: G34 v1.5, Proposition 7.1 and Lemma 7.2 (the cellular cochains on the cells lifted from the
base decomposition); Hatcher, Algebraic Topology, §§1.3, 2.1, 2.2 (lifted cells of a branched
Galois cover); `appendix_cells_of_base_sheet` (a family with the base and sheet of `A`, with
injective vertices and triangle cells), `appendix_cells_unique` (its cells are those of `A`) and
`GaloisCurveCover.peripheral_edge_cells` (edge cells from `projects` and `deck`). -/
theorem appendix_cells_attachments (A : AppendixCells) :
    Function.Injective A.cells.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells) ∧
      hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri :=
  appendix_cells_attachments_aux A appendix_cells_of_base_sheet appendix_cells_unique

example (A : AppendixCells) : Function.Injective A.cells.vert :=
  (appendix_cells_attachments A).1

/-- Two explicit Appendix cell families on the same base decomposition give coordinates that
differ by one unit scalar.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A; Hatcher, Algebraic Topology, §1.3
(two start sheets with the printed root monodromy differ by a deck transformation commuting with
the roots, hence central); `appendix_cells_unique` (applied to the family moved by that central
element); Schur's lemma for the scalar action of the centre. -/
theorem appendix_cells_coordinates_central (A A' : AppendixCells) (hb : A.base = A'.base)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A'.coordinatesOf hv' he' ht' x = (u : ParabolicK) • A.coordinatesOf hv he ht x :=
  appendix_cells_coordinates_central_aux A A' hb hv he ht hv' he' ht'

example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A.coordinatesOf hv he ht x = (u : ParabolicK) • A.coordinatesOf hv he ht x :=
  appendix_cells_coordinates_central A A rfl hv he ht hv he ht

/-- Two explicit Appendix cell families with the same start sheet give equal coordinates.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A; Farb–Margalit, A Primer on Mapping
Class Groups, Theorem 8.8 and Theorem 4.6 (two base decompositions with the same based classes
differ by a homeomorphism isotopic to the identity rel the basepoint, the centre of the free group
of rank 19 being trivial); Hatcher, Algebraic Topology, §1.3 (the lift of that isotopy fixes the
start sheet) and `appendix_cells_unique`. -/
theorem appendix_cells_coordinates_base_indep (A A' : AppendixCells)
    (hs : HEq A.sheet A'.sheet)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri) :
    A'.coordinatesOf hv' he' ht' = A.coordinatesOf hv he ht :=
  appendix_cells_coordinates_base_indep_aux A A' hs hv he ht hv' he' ht'

example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    A.coordinatesOf hv he ht = A.coordinatesOf hv he ht :=
  appendix_cells_coordinates_base_indep A A HEq.rfl hv he ht hv he ht

/-- Coordinates read through two explicit Appendix cell families differ by one unit scalar.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A; Farb–Margalit, A Primer on Mapping
Class Groups, Theorem 8.8 (a homeomorphism of the punctured sphere acting trivially on the
fundamental group up to conjugation is isotopic to the identity) and Theorem 4.6 (the Birman exact
sequence, for the based step, with the trivial centre of the free group of rank 19); Hatcher, Algebraic Topology, §1.3 (the lifts differ
by a deck transformation commuting with the root monodromy, hence central); Schur's lemma for the
scalar action of the centre; through `appendix_cells_coordinates_central` and
`appendix_cells_coordinates_base_indep`, with the intermediate family over `A'.base` started at
`A.sheet` from `appendix_cells_of_base_sheet`. -/
theorem appendix_cells_coordinates_unit (A A' : AppendixCells)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A'.coordinatesOf hv' he' ht' x = (u : ParabolicK) • A.coordinatesOf hv he ht x :=
  appendix_cells_coordinates_unit_aux A A' hv he ht hv' he' ht'
    (fun B B' hb ↦ appendix_cells_coordinates_central B B' hb)
    (fun B B' hs ↦ appendix_cells_coordinates_base_indep B B' hs) appendix_cells_of_base_sheet

example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A.coordinatesOf hv he ht x = (u : ParabolicK) • A.coordinatesOf hv he ht x :=
  ⟨1, fun x ↦ by rw [Units.val_one, one_smul]⟩

#print axioms appendix_base_classes_presentation
#print axioms appendix_sheet_exists
#print axioms appendix_cells_of_base_sheet
#print axioms appendix_cells_nonempty
#print axioms appendix_cells_unique
#print axioms appendix_cells_attachments
#print axioms appendix_cells_coordinates_central
#print axioms appendix_cells_coordinates_base_indep
#print axioms appendix_cells_coordinates_unit

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
