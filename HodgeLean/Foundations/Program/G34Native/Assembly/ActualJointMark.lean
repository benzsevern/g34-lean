module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualAppendixPin
public import HodgeLean.Foundations.Program.G34Native.Assembly.CanonicalLeftMark

/-! # The left mark determined by the appendix-cell marking, and the scalar-extension law

For an Appendix A cell pin `p`, `p.marking` is a rational marking of the reference fibre that
carries the transported Prym operator to multiplication by `ω = √-3` on `(Fin 4 ⊕ Fin 4) → K`.
`canonicalPin p` keeps the cells, endpoint comparison and compact-column law of `p` and replaces
its left mark by the one this marking determines (`CanonicalLeftMark.leftMark`). At that pin the
scalar-extension compatibility premise `hframe_compat_scalarExtension` of
`g34_actual_theoremA_of_premises` holds for every `j` (`canonicalPin_frame_compat`).
`jointAppendixCells` is this pin at `G34ActualPins.slitComparison`, `curvePeriodMarks` and
`G34ActualAppendixPin.appendixCells`; `joint_appendix_frame_realized` packages it.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34ActualJointMark

open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j

variable (slitPin : G34SlitComparisonPin) {curvePin : G34CurvePeriodMarkPin slitPin}

set_option maxHeartbeats 400000 in
/-- The Prym operator of the selected fibre, transported to the rational reference fibre along
the slit comparison; `marked_diagonal_operator` is its scalar extension.
Source: the definition of `marked_diagonal_operator`. -/
def referenceOperator : Module.End ℚ ((L).fiber ref) :=
  ((D).compare ref (D).reference_pos).symm.toLinearMap ∘ₗ
    ((Prym).fiber (index D)).W.J ∘ₗ ((D).compare ref (D).reference_pos).toLinearMap

set_option maxHeartbeats 400000 in
/-- `marked_diagonal_operator` is the scalar extension of `referenceOperator`.
Source: `LinearMap.baseChange_comp`. -/
theorem diagonal_operator_eq :
    marked_diagonal_operator D = (referenceOperator slitPin).baseChange ℂ := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul z x => rfl
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)

variable {slitPin}

set_option maxHeartbeats 400000 in
/-- The rational Appendix A coordinates carry the base Prym operator to multiplication by `ω`.
Source: `equiv_omega_smul` and the `K`-linearity of `AppendixCells.coordinatesOf`. -/
theorem rationalCoordinates_J (p : G34PhiAppendixCellPin slitPin curvePin)
    (y : HQ (BasePrym).X 1) :
    p.rationalCoordinates ((BasePrym).W.J y) =
      (QuadraticAlgebra.omega : ParabolicK) • p.rationalCoordinates y := by
  have hw : (WithJ.equiv (a := -3) ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm ((BasePrym).W.J y) =
      (QuadraticAlgebra.omega : ParabolicK) •
        (WithJ.equiv (a := -3) ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm y := by
    apply (WithJ.equiv (a := -3) ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).injective
    rw [equiv_omega_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments p.cells
  change p.cells.coordinatesOf ha.1 ha.2.1 ha.2.2
      ((WithJ.equiv (a := -3) ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm ((BasePrym).W.J y)) =
    (QuadraticAlgebra.omega : ParabolicK) • p.cells.coordinatesOf ha.1 ha.2.1 ha.2.2
      ((WithJ.equiv (a := -3) ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm y)
  rw [hw, map_smul]

set_option maxHeartbeats 400000 in
/-- The marking of an appendix pin carries `referenceOperator` to multiplication by `ω`.
Source: `G34PhiAppendixCellPin.endpointQuadratic` and `rationalCoordinates_J`. -/
theorem marking_operator (p : G34PhiAppendixCellPin slitPin curvePin) (x : (L).fiber ref) :
    p.marking (referenceOperator slitPin x) =
      (QuadraticAlgebra.omega : ParabolicK) • p.marking x := by
  have h1 := congrArg (fun y ↦ p.rationalCoordinates (p.endpointComparison y))
    (((D).compare ref (D).reference_pos).apply_symm_apply
      (((Prym).fiber (index D)).W.J ((D).compare ref (D).reference_pos x)))
  exact h1.trans ((congrArg p.rationalCoordinates (p.endpointQuadratic _)).trans
    (rationalCoordinates_J p _))

set_option maxHeartbeats 400000 in
/-- The left mark determined by the marking of `p`: `eᵢ` goes to the `root`-eigencomponent of
`1 ⊗ p.marking⁻¹ eᵢ`; its inverse reads `p.marking ⊗ ℂ` through `hp_embed`.
Source: `CanonicalLeftMark.leftMark`, `marking_operator` and `diagonal_operator_eq`. -/
def canonicalLeftMark (p : G34PhiAppendixCellPin slitPin curvePin) :
    Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (hp_embed QuadraticAlgebra.omega) :=
  CanonicalLeftMark.leftMark (Φ := p.marking) (J := referenceOperator slitPin)
    (Jc := marked_diagonal_operator D) (marking_operator p) (diagonal_operator_eq slitPin)

set_option maxHeartbeats 400000 in
/-- Characterisation of `canonicalLeftMark`: the image of `v` is
`∑ᵢ vᵢ • proj (1 ⊗ p.marking⁻¹ eᵢ)`, with `proj` the `root`-eigenprojection.
Source: `CanonicalLeftMark.leftMark_apply`. -/
theorem canonicalLeftMark_apply (p : G34PhiAppendixCellPin slitPin curvePin) (v : Ambient) :
    ((canonicalLeftMark p v).1 : ℂ ⊗[ℚ] (L).fiber ref) =
      ∑ i, v i • CanonicalLeftMark.proj (marked_diagonal_operator D)
        (1 ⊗ₜ p.marking.symm (Pi.single i 1)) := rfl

set_option maxHeartbeats 400000 in
/-- Reading `canonicalLeftMark p v` through `p.marking ⊗ ℂ` and `hp_embed` returns `v`.
Source: `CanonicalLeftMark.eval_incl`. -/
theorem eval_canonicalLeftMark (p : G34PhiAppendixCellPin slitPin curvePin) (v : Ambient) :
    CanonicalLeftMark.eval p.marking ((canonicalLeftMark p v).1 : ℂ ⊗[ℚ] (L).fiber ref) = v :=
  CanonicalLeftMark.eval_incl (marking_operator p) (diagonal_operator_eq slitPin) v

set_option maxHeartbeats 400000 in
/-- The appendix pin `p` with its left mark replaced by `canonicalLeftMark p`.
Source: `canonicalLeftMark`. -/
def canonicalPin (p : G34PhiAppendixCellPin slitPin curvePin) :
    G34PhiAppendixCellPin slitPin curvePin :=
  { p with leftMark := canonicalLeftMark p }

theorem canonicalPin_cells (p : G34PhiAppendixCellPin slitPin curvePin) :
    (canonicalPin p).cells = p.cells := rfl

theorem canonicalPin_endpointComparison (p : G34PhiAppendixCellPin slitPin curvePin) :
    (canonicalPin p).endpointComparison = p.endpointComparison := rfl

theorem canonicalPin_marking (p : G34PhiAppendixCellPin slitPin curvePin) :
    (canonicalPin p).marking = p.marking := rfl

theorem canonicalPin_leftMark (p : G34PhiAppendixCellPin slitPin curvePin) :
    (canonicalPin p).leftMark = canonicalLeftMark p := rfl

set_option maxHeartbeats 400000 in
/-- The matrix `1 - c N_j` mapped along `hp_embed` is `1 - M_j`.
Source: the definition of `g34b_Mlog`. -/
theorem map_unipotent (j : Fin 17) :
    (1 + (((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK)) • g34b_N j).map hp_embed =
      1 - M(j) := by
  ext a b
  simp only [g34b_Mlog, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, map_add, map_mul, map_intCast]
  by_cases h : a = b <;> simp [Matrix.one_apply, h, sub_eq_add_neg]

set_option maxHeartbeats 400000 in
/-- At `canonicalPin p` the scalar-extension compatibility premise of
`g34_actual_theoremA_of_premises` holds for every `j`.
Source: `CanonicalLeftMark.baseChange_comp_incl` and `map_unipotent`. -/
theorem canonicalPin_frame_compat (p : G34PhiAppendixCellPin slitPin curvePin) : ∀ j,
    (∀ x, (canonicalPin p).marking
        (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (canonicalPin p).marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) ((canonicalPin p).marking x)) →
    (T(j)).baseChange ℂ ∘ₗ (canonicalPin p).leftEmbed =
      (canonicalPin p).leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)) := by
  intro j hT
  have hT' : ∀ x, p.marking (T(j) x) =
      (1 + (((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK)) • g34b_N j).mulVec
        (p.marking x) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.toLin'_apply]
    exact hT x
  have h := CanonicalLeftMark.baseChange_comp_incl (marking_operator p)
    (diagonal_operator_eq slitPin) (T(j)) _ hT'
  rw [map_unipotent, map_sub, Matrix.toLin'_one] at h
  exact h

/-! ### The joint instance at the chosen slit and curve pins -/

set_option maxHeartbeats 400000 in
/-- The appendix pin at the chosen slit and curve pins whose left mark is read from its own
marking: the cells `markedReferenceAppendixCellFamily` and the endpoint comparison of
`G34ActualAppendixPin.appendixCells`, with `canonicalLeftMark`.
Source: `canonicalPin` and `G34ActualAppendixPin.appendixCells`. -/
def jointAppendixCells :
    G34PhiAppendixCellPin G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks :=
  canonicalPin G34ActualAppendixPin.appendixCells

theorem jointAppendixCells_cells :
    jointAppendixCells.cells = markedReferenceAppendixCellFamily := rfl

theorem jointAppendixCells_marking :
    jointAppendixCells.marking = G34ActualAppendixPin.appendixCells.marking := rfl

set_option maxHeartbeats 400000 in
/-- At the chosen slit and curve pins there is an appendix pin with the cells and marking of
`G34ActualAppendixPin.appendixCells` that satisfies the scalar-extension compatibility
premise for every `j`.
Source: `jointAppendixCells` and `canonicalPin_frame_compat`. -/
theorem joint_appendix_frame_realized :
    ∃ p : G34PhiAppendixCellPin G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks,
      p.cells = markedReferenceAppendixCellFamily ∧
      p.marking = G34ActualAppendixPin.appendixCells.marking ∧
      ∀ j, (∀ x, p.marking (boundary_monodromy
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).variation
            (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData
              G34ActualPins.slitComparison.data).reference) j x) =
          p.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
            Matrix.toLin' (g34b_N j) (p.marking x)) →
        (boundary_monodromy
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).variation
            (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData
              G34ActualPins.slitComparison.data).reference) j).toLinearMap.baseChange ℂ ∘ₗ
            p.leftEmbed =
          p.leftEmbed ∘ₗ (1 - Matrix.toLin' (g34b_Mlog hp_embed 1
            (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) j)) :=
  ⟨jointAppendixCells, rfl, rfl, canonicalPin_frame_compat G34ActualAppendixPin.appendixCells⟩

/-! ### Examples -/

example (p : G34PhiAppendixCellPin slitPin curvePin) (x : (L).fiber ref) :
    referenceOperator slitPin (referenceOperator slitPin x) = (-3 : ℚ) • x :=
  CanonicalLeftMark.J_J (marking_operator p) x

example (p : G34PhiAppendixCellPin slitPin curvePin) :
    CanonicalLeftMark.eval p.marking ((canonicalLeftMark p (Pi.single (Sum.inl 0) 1)).1)
      (Sum.inr 0) = 0 := by
  rw [eval_canonicalLeftMark, Pi.single_eq_of_ne Sum.inr_ne_inl]

example (p : G34PhiAppendixCellPin slitPin curvePin) :
    CanonicalLeftMark.eval p.marking ((canonicalPin p).leftEmbed fun _ ↦ 2) (Sum.inl 3) = 2 :=
  congrFun (eval_canonicalLeftMark p fun _ ↦ 2) (Sum.inl 3)

example :
    CanonicalLeftMark.eval G34ActualAppendixPin.appendixCells.marking
      (jointAppendixCells.leftEmbed (Pi.single (Sum.inr 2) 5)) (Sum.inr 2) = 5 :=
  (congrFun (eval_canonicalLeftMark _ (Pi.single (Sum.inr 2) 5)) (Sum.inr 2)).trans
    (Pi.single_eq_same _ _)

#print axioms canonicalLeftMark
#print axioms canonicalPin_frame_compat
#print axioms jointAppendixCells
#print axioms joint_appendix_frame_realized

end HodgeLean.Foundations.Program.G34Native.G34ActualJointMark
