module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap
public import HodgeLean.Foundations.Program.G34Native.Assembly.ModelCellsCoordinates
public import HodgeLean.Foundations.Program.G34Native.PolarizedCoverCellularSplit
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCellularComparison
public import HodgeLean.Foundations.Program.G34Native.PrintedComponentParabolicComparison
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicBasis

/-! # Proofs: the base Prym polarization read through the Appendix A cell coordinates

Bodies of `G34BasePrymCellsForm.basePrym_reads_cellsForm`. The chain is the Proposition 7.1 chain:
`factor_intersection_transport_aux` (scale `ε/6`, `ε = ±1`), `weilHermitian_similarity_of_re`,
`printedTupleCellular_cup` (factor `|G|`), `parabolicTupleEqEquiv_cup` and
`printedParabolicBasis_gram` (Gram matrix `g34b_hGram`, the matrix of `cellsForm`). -/

@[expose] public section

noncomputable section

open CategoryTheory HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.WeilHermitian
open HodgeLean.Foundations.Symplectic
open scoped Matrix

namespace HodgeLean.Foundations.Program.G34Native.G34BasePrymCellsForm

open G34ModelCoordinates
open MarkedReferenceAppendixCells (AppendixCells)

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "C₀" => markedPrintedCover printedCoverBase
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

set_option maxHeartbeats 400000 in
/-- The Hermitian form of the fixed reflection factor is a nonzero rational multiple of `ω` times
the cellular cup product, read through the cellular comparison `printedFactorCellularEquiv` itself
(the linear branch of `reflection_factor_cellular_polarization_split`, with its isomorphism named).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §7, Proposition 7.1 and Lemma 7.2 (checked against source);
`factor_intersection_transport_aux`, `weilHermitian_similarity_of_re`. -/
theorem factor_hermitian_cellular_cup
    (D : GaloisCurveCover PrintedReflectionGroup 20)
    (hN : g34h_Nielsen (fun j => printedMatrix (D.root j)))
    (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hdeck : ∀ (h : PrintedReflectionGroup) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε)) :
    let B := printedCurveFactor D
    let P := B.fiber D
    let hT := torusCohomology_cupProductOf P.X
    letI := hT.finite
    let E := polarizationForm hT (B.nondegenerate D)
    let J : {j : Module.End ℚ (HQ P.X 1) // j ∘ₗ j = (-3 : ℚ) • LinearMap.id} :=
      ⟨P.W.J, P.W.J_sq⟩
    let H := weilHermitian E J
      (by simpa [E, polarizationForm] using
        (isRosatiSkew_iff_dualForm (B.nondegenerate D) P.W.J).1 (B.rosati D))
    let e := printedFactorCellularEquiv D hN F hv he ht hdeck
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x y, H x y = (c : ParabolicK) * ((QuadraticAlgebra.omega : ParabolicK) *
      hg4_cupH1 printedParabolicRepresentation D.root 1 (e x) (e y)) := by
  intro B P hT E J H e
  obtain ⟨hp, hg⟩ := printedMatrix_nielsen hN
  obtain ⟨c, hc, h⟩ := factor_intersection_transport_aux D (by decide) hp hg
    F hv he ht hdeck (fun P hP Q hQ w hw φ hφ z ↦
      smooth_cap_intersection_aux P hP Q hQ w hw φ hφ z)
  refine ⟨c, hc, fun x y ↦ ?_⟩
  refine weilHermitian_similarity_of_re J E _
    (hg4_cupH1 printedParabolicRepresentation D.root 1) e.toLinearMap c (fun u v ↦ ?_) x y
  have hh := h (e u) (e v)
  change E (WithJ.equiv J ((printedFactorCellularEquiv D hN F hv he ht hdeck).symm (e u)))
    (WithJ.equiv J ((printedFactorCellularEquiv D hN F hv he ht hdeck).symm (e v))) = _ at hh
  simpa only [show printedFactorCellularEquiv D hN F hv he ht hdeck = e from rfl,
    LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe] using hh

set_option maxHeartbeats 400000 in
/-- `ω` times the descended cup product of the printed tuple, read in the retained basis, is the
cells' form.
Source: `printedParabolicBasis_gram`; `Matrix`-reading of a sesquilinear form
(`apply_eq_star_dotProduct_toMatrix₂_mulVec`). -/
theorem printedParabolicHermitian_eq_cellsForm (p q : pc_Vpar printedParabolicTuple) :
    printedParabolicHermitian p q =
      cellsForm (printedParabolicBasis.equivFun p) (printedParabolicBasis.equivFun q) := by
  rw [apply_eq_star_dotProduct_toMatrix₂_mulVec printedParabolicBasis, printedParabolicBasis_gram,
    cellsForm_apply]
  rfl

set_option maxHeartbeats 400000 in
/-- The descended cup product of the base cover's tuple, transported to the printed tuple and read
in the retained basis.
Source: `printedCoverParabolicHermitian`, `parabolicTupleEqEquiv_cup`,
`printedParabolicHermitian_eq_cellsForm`. -/
theorem coverHermitian_eq_cellsForm (u v : pc_Vpar (printedCoverParabolicTuple printedCoverBase)) :
    printedCoverParabolicHermitian printedCoverBase u v =
      cellsForm
        (printedParabolicBasis.equivFun (parabolicTupleEqEquiv printedCoverParabolicTuple_base u))
        (printedParabolicBasis.equivFun (parabolicTupleEqEquiv printedCoverParabolicTuple_base v)) := by
  rw [← printedParabolicHermitian_eq_cellsForm]
  change (QuadraticAlgebra.omega : ParabolicK) * pc_SPar (printedCoverParabolicTuple printedCoverBase)
      1 u v = (QuadraticAlgebra.omega : ParabolicK) * pc_SPar printedParabolicTuple 1 _ _
  rw [parabolicTupleEqEquiv_cup]

set_option maxHeartbeats 400000 in
/-- Explicit Appendix A cells read the base Prym polarization as a nonzero rational multiple of the
`ϑ`-coefficient of the cells' form, through `AppendixCells.coordinatesOf`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §7, Proposition 7.1, Lemma 7.2 and Appendix A (checked
against source); `factor_hermitian_cellular_cup`, `printedTupleCellular_cup`,
`coverHermitian_eq_cellsForm`. -/
theorem appendixCells_reads_cellsForm (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x y : HQ (BasePrym).X 1,
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
          ((Prym).nondegenerate printedCoverBase) x y =
        ((c : 𝕂) * cellsForm
          (A.coordinatesOf hv he ht ((WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm x))
          (A.coordinatesOf hv he ht ((WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm y))).im := by
  obtain ⟨c, hc, hH⟩ := factor_hermitian_cellular_cup C₀
    (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) A.cells hv he ht A.deck
  refine ⟨c * (Fintype.card PrintedReflectionGroup : ℚ), mul_ne_zero hc
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), fun x y ↦ ?_⟩
  have h1 := hH ((WithJ.equiv _).symm x) ((WithJ.equiv _).symm y)
  rw [printedTupleCellular_cup printedCoverBase (C₀).root
    (markedPrintedCover_root_eq printedCoverBase), coverHermitian_eq_cellsForm] at h1
  have h2 := congrArg QuadraticAlgebra.im h1
  rw [im_weilHermitian] at h2
  refine h2.trans ?_
  push_cast
  rw [mul_assoc]
  rfl

set_option maxHeartbeats 400000 in
/-- Body of `basePrym_reads_cellsForm`.
Source: `appendixCells_reads_cellsForm`; `G34PhiAppendixCellPin.rationalCoordinates`. -/
theorem basePrym_reads_cellsForm_aux {slitPin : G34SlitComparisonPin}
    {curvePin : G34CurvePeriodMarkPin slitPin} (pin : G34PhiAppendixCellPin slitPin curvePin) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x y : HQ (BasePrym).X 1,
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
          ((Prym).nondegenerate printedCoverBase) x y =
        ((c : 𝕂) * cellsForm (pin.rationalCoordinates x) (pin.rationalCoordinates y)).im := by
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments pin.cells
  exact appendixCells_reads_cellsForm pin.cells ha.1 ha.2.1 ha.2.2

#print axioms factor_hermitian_cellular_cup
#print axioms printedParabolicHermitian_eq_cellsForm
#print axioms coverHermitian_eq_cellsForm
#print axioms appendixCells_reads_cellsForm
#print axioms basePrym_reads_cellsForm_aux

end HodgeLean.Foundations.Program.G34Native.G34BasePrymCellsForm
