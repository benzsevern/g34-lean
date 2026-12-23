module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ModelCellsCoordinates
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualJointMark

/-! # Retained markings built through the model coordinates keep their laws

`G34ModelCoordinates.modelCoords seed : HQ (Model seed) ≃ K⁸` carries the quadratic action to
multiplication by `ϑ = √-3` and the model polarization form to the `ϑ`-coefficient of the cells'
Hermitian form `ūᵀ (ϑ S) v`. This file reads markings through it:

* `markOf seed Φ = Φ⁻¹ ∘ modelCoords seed` for `K⁸` coordinates `Φ` of a Weil fibre `P`. If `Φ`
  carries `J_P` to multiplication by `ϑ`, `markOf` intertwines the quadratic actions
  (`markOf_quadratic`); if `Φ` carries the polarization form of `P` to the `ϑ`-coefficient of the
  cells' form, `markOf` carries the model polarization vector to that of `P`
  (`markOf_polarization`).
* `retainedMarkOf seed Φ` is a `G34RetainedPeriodPin.Marking seed` built this way from
  coordinates `Φ t` of every selected Prym fibre; `retainedMarkOf_quadratic` and
  `retainedMarkOf_polarization` give the binders `hJ` and `hpol` of
  `g34_actual_theoremA_of_premises`.
* For an Appendix A cell pin `p`, `referenceMarkOf p seed = p.marking⁻¹ ∘ modelCoords seed` marks
  the rational reference fibre; `p.marking` reads it back as `modelCoords seed`
  (`marking_referenceMarkOf`), and it carries the model action to `referenceOperator`
  (`referenceMarkOf_J`). `baseMarkOf p seed` is the same through `p.rationalCoordinates`, onto the
  base Prym fibre. At `jointAppendixCells` these are tied to `jointAppendixCells.marking`.

The polarization hypothesis on the Prym side (the polarization form read through the cell
coordinates is the `ϑ`-coefficient of `ūᵀ (ϑ S) v`, scale `1`) is Appendix A content
(G34 v1.5, Proposition 7.1 and Lemma 7.2); it is an argument here, not a supplier.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program.G34Native.G34ModelRetainedMark

open G34ModelCoordinates
open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Idx" => (Fin 4 ⊕ Fin 4)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

/-! ### Markings read through coordinates -/

set_option maxHeartbeats 400000 in
/-- The marking `Φ⁻¹ ∘ modelCoords seed` of a fibre `P` with `K⁸` coordinates `Φ`.
Source: `G34ModelCoordinates.modelCoords`. -/
def markOf (seed : wtr_Domain 4) {P : wtr_Variety 4} (Φ : HQ P.X 1 ≃ₗ[ℚ] (Idx → 𝕂)) :
    HQ (modelFibre seed).X 1 ≃ₗ[ℚ] HQ P.X 1 :=
  (modelCoords seed).trans Φ.symm

theorem coords_markOf (seed : wtr_Domain 4) {P : wtr_Variety 4} (Φ : HQ P.X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (x : HQ (modelFibre seed).X 1) : Φ (markOf seed Φ x) = modelCoords seed x :=
  Φ.apply_symm_apply _

set_option maxHeartbeats 400000 in
/-- If `Φ` carries `J_P` to multiplication by `ϑ`, `markOf seed Φ` intertwines the quadratic
actions.
Source: `G34ModelCoordinates.modelCoords_J`. -/
theorem markOf_quadratic (seed : wtr_Domain 4) {P : wtr_Variety 4}
    (Φ : HQ P.X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (hΦ : ∀ y, Φ (P.W.J y) = (QuadraticAlgebra.omega : 𝕂) • Φ y)
    (x : HQ (modelFibre seed).X 1) :
    markOf seed Φ ((modelFibre seed).W.J x) = P.W.J (markOf seed Φ x) := by
  apply Φ.injective
  rw [coords_markOf, hΦ, coords_markOf, modelCoords_J]

set_option maxHeartbeats 400000 in
/-- If `Φ` carries the polarization form of `P` to the `ϑ`-coefficient of the cells' Hermitian
form, `markOf seed Φ` carries the model polarization vector to that of `P`.
Source: `G34ModelCoordinates.modelCoords_form`, `b60c_bivector_map_of_dualForm`. -/
theorem markOf_polarization (seed : wtr_Domain 4) {P : wtr_Variety 4}
    (Φ : HQ P.X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf P.X) P.pol))
    (hΦ : ∀ y y', polarizationForm (torusCohomology_cupProductOf P.X) hnd y y' =
      (cellsForm (Φ y) (Φ y')).im) :
    exteriorPower.map 2 (markOf seed Φ).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (modelFibre seed).X)
          (modelFibre seed).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol := by
  let _ := (torusCohomology_cupProductOf (modelFibre seed).X).finite
  let _ := (torusCohomology_cupProductOf P.X).finite
  apply b60c_bivector_map_of_dualForm _ (modelFibre_member seed).polarized.nondegenerate hnd
  intro x y
  have h := hΦ (markOf seed Φ x) (markOf seed Φ y)
  rw [coords_markOf, coords_markOf, ← modelCoords_form] at h
  exact h

/-! ### The retained binders -/

set_option maxHeartbeats 400000 in
/-- The retained marking built from `K⁸` coordinates `Φ t` of every selected Prym fibre:
`(Φ t)⁻¹ ∘ modelCoords seed`.
Source: `markOf`. -/
def retainedMarkOf (seed : wtr_Domain 4)
    (Φ : ∀ t : marked_smoothing_domain retainedSmoothingW,
      HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂)) :
    G34RetainedPeriodPin.Marking seed :=
  fun t ↦ markOf seed (Φ t)

set_option maxHeartbeats 400000 in
/-- The quadratic-action binder `hJ` for `retainedMarkOf`.
Source: `markOf_quadratic`. -/
theorem retainedMarkOf_quadratic (seed : wtr_Domain 4)
    (Φ : ∀ t : marked_smoothing_domain retainedSmoothingW,
      HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (hΦ : ∀ t y, Φ t ((retainedPrymFibre t).W.J y) = (QuadraticAlgebra.omega : 𝕂) • Φ t y) :
    G34RetainedPeriodPin.RespectsQuadraticAction (retainedMarkOf seed Φ) :=
  fun t x ↦ markOf_quadratic seed (Φ t) (hΦ t) x

set_option maxHeartbeats 400000 in
/-- The polarization binder `hpol` for `retainedMarkOf`.
Source: `markOf_polarization`. -/
theorem retainedMarkOf_polarization (seed : wtr_Domain 4)
    (Φ : ∀ t : marked_smoothing_domain retainedSmoothingW,
      HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (hnd : ∀ t, IsNondegenerate (polarizationVec
      (torusCohomology_cupProductOf (retainedPrymFibre t).X) (retainedPrymFibre t).pol))
    (hΦ : ∀ t y y', polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (hnd t) y y' = (cellsForm (Φ t y) (Φ t y')).im) :
    G34RetainedPeriodPin.RespectsPolarization (retainedMarkOf seed Φ) :=
  fun t ↦ markOf_polarization seed (Φ t) (hnd t) (hΦ t)

/-! ### Through the marking of an Appendix A cell pin -/

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

set_option maxHeartbeats 400000 in
/-- The model fibre marked onto the rational reference fibre through the marking of `p`:
`p.marking⁻¹ ∘ modelCoords seed`.
Source: `G34PhiAppendixCellPin.marking`, `G34ModelCoordinates.modelCoords`. -/
def referenceMarkOf (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4) :
    HQ (modelFibre seed).X 1 ≃ₗ[ℚ] (L).fiber ref :=
  (modelCoords seed).trans p.marking.symm

/-- `p.marking` reads `referenceMarkOf p seed` back as the model coordinates. -/
theorem marking_referenceMarkOf (p : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4) (x : HQ (modelFibre seed).X 1) :
    p.marking (referenceMarkOf p seed x) = modelCoords seed x :=
  p.marking.apply_symm_apply _

set_option maxHeartbeats 400000 in
/-- `referenceMarkOf p seed` carries the model action to the transported Prym operator of the
reference fibre.
Source: `G34ActualJointMark.marking_operator`, `G34ModelCoordinates.modelCoords_J`. -/
theorem referenceMarkOf_J (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (x : HQ (modelFibre seed).X 1) :
    referenceMarkOf p seed ((modelFibre seed).W.J x) =
      G34ActualJointMark.referenceOperator slitPin (referenceMarkOf p seed x) := by
  apply p.marking.injective
  rw [G34ActualJointMark.marking_operator, marking_referenceMarkOf, marking_referenceMarkOf,
    modelCoords_J]

set_option maxHeartbeats 400000 in
/-- The model fibre marked onto the base Prym fibre through the rational Appendix A coordinates
of `p`: `markOf seed p.rationalCoordinates`.
Source: `markOf`, `G34PhiAppendixCellPin.rationalCoordinates`. -/
def baseMarkOf (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4) :
    HQ (modelFibre seed).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1 :=
  markOf seed p.rationalCoordinates

set_option maxHeartbeats 400000 in
/-- `baseMarkOf p seed` intertwines the quadratic actions.
Source: `markOf_quadratic`, `G34ActualJointMark.rationalCoordinates_J`. -/
theorem baseMarkOf_J (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (x : HQ (modelFibre seed).X 1) :
    baseMarkOf p seed ((modelFibre seed).W.J x) = (BasePrym).W.J (baseMarkOf p seed x) :=
  markOf_quadratic seed p.rationalCoordinates (G34ActualJointMark.rationalCoordinates_J p) x

set_option maxHeartbeats 400000 in
/-- `baseMarkOf p seed` carries the model polarization vector to that of the base Prym fibre,
given that the cells of `p` read the base polarization form as the `ϑ`-coefficient of
`ūᵀ (ϑ S) v` (Appendix A content).
Source: `markOf_polarization`; G34 v1.5, Proposition 7.1 and Lemma 7.2 (`h = ϑ𝒮`). -/
theorem baseMarkOf_polarization (p : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4)
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (BasePrym).X)
      (BasePrym).pol))
    (hcells : ∀ y y', polarizationForm (torusCohomology_cupProductOf (BasePrym).X) hnd y y' =
      (cellsForm (p.rationalCoordinates y) (p.rationalCoordinates y')).im) :
    exteriorPower.map 2 (baseMarkOf p seed).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (modelFibre seed).X)
          (modelFibre seed).pol) =
      polarizationVec (torusCohomology_cupProductOf (BasePrym).X) (BasePrym).pol :=
  markOf_polarization seed p.rationalCoordinates hnd hcells

/-! ### At the joint appendix pin -/

set_option maxHeartbeats 400000 in
/-- At the joint appendix pin, the reference marking through the model coordinates is read back
by `jointAppendixCells.marking` as the model coordinates and carries the model action to the
reference operator.
Source: `marking_referenceMarkOf`, `referenceMarkOf_J`, `G34ActualJointMark.jointAppendixCells`. -/
theorem joint_referenceMark (seed : wtr_Domain 4) :
    (∀ x, G34ActualJointMark.jointAppendixCells.marking
        (referenceMarkOf G34ActualJointMark.jointAppendixCells seed x) = modelCoords seed x) ∧
      ∀ x, referenceMarkOf G34ActualJointMark.jointAppendixCells seed
          ((modelFibre seed).W.J x) =
        G34ActualJointMark.referenceOperator G34ActualPins.slitComparison
          (referenceMarkOf G34ActualJointMark.jointAppendixCells seed x) :=
  ⟨marking_referenceMarkOf _ seed, referenceMarkOf_J _ seed⟩

#print axioms markOf_quadratic
#print axioms markOf_polarization
#print axioms retainedMarkOf
#print axioms retainedMarkOf_quadratic
#print axioms retainedMarkOf_polarization
#print axioms referenceMarkOf_J
#print axioms baseMarkOf_J
#print axioms baseMarkOf_polarization
#print axioms joint_referenceMark

end HodgeLean.Foundations.Program.G34Native.G34ModelRetainedMark
