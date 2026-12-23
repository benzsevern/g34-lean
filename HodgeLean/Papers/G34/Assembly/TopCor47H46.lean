module

public import HodgeLean.Papers.G34.Assembly.Prop46HFixed
public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Papers.G34.Assembly.Prop46Milne
public import HodgeLean.Papers.G34.Assembly.TopCor47
public import HodgeLean.Foundations.Program.G34Native.Assembly.GermScale
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualS2

/-!
# Top's `hCor47` from the three h46 statements (bridge B0)

* `g34_top_hCor47_of_h46_units`: Top's `hCor47` binder at the census germ `g34UnitGerm`, from a
  rational Schoen dual `y` at `Prop46.canonicalSignedFrame`, its nonzero pairing `hpair`, and
  Milne invariance `hinv` of the pulled-back coupled classes at `Prop46.markedMilneData`:
  `g34_top_hCor47_of_Prop46` applied to `g34_actual_Cor47_of_invariant_pullback`.
* `g34_amended_rank_actual_of_h46_units` (B0+): amended binders and rank at the actual pins from
  `principalPath`, `y`, `hpair`, `hinv`; it is `G34ActualS2.g34_amended_rank_actual_of_Cor47`
  applied to B0, so it is also the check that B0's conclusion is accepted as the `hCor47` binder.

Non-vacuity of the conclusion at `g34UnitGerm`: `g34_top_hCor47_unitGerm_nonvacuous`
(`TopCor47Checks`), which shows the retained slit patch meets the census germ.
Assembly instrument: implication from the listed premises; it is not evidence that they hold.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Top's `hCor47` at the census germ from the three h46 statements at the named values
(the canonical signed frame and the explicit Milne package).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`), Steps 1–3, and
Corollary 4.7 (`cor:everymember`), restricted to the retained smoothing slit of §8.2, Lemma 8.3
(checked against source). -/
public theorem g34_top_hCor47_of_h46_units
    (y : Prop46.SchoenDual Prop46.canonicalSignedFrame)
    (hpair : ∀ s (hv : 2 * Prop46.tailHalfDegree s +
        2 * (Prop46.complementDimension s - Prop46.tailHalfDegree s) =
        2 * Prop46.complementDimension s),
      (cupProductOf (Prop46.complementProduct s).X).cupC hv
        (Prop46.framedTail s (Prop46.canonicalSignedFrame.vectors s)) (y.value s) ≠ 0)
    (hinv : Prop46.PulledCoupledInvariant Prop46.canonicalSignedFrame Prop46.markedMilneData) :
    ∀ u (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))),
      wtr_WeilAlg (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) :=
  g34_top_hCor47_of_Prop46
    (g34_actual_Cor47_of_invariant_pullback Prop46.canonicalSignedFrame y
      Prop46.markedMilneData hpair hinv) g34UnitGerm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- **B0+.** Amended binders and full rank at the actual pins from `principalPath` and the three h46
statements: `G34ActualS2.g34_amended_rank_actual_of_Cor47` applied to `g34_top_hCor47_of_h46_units`.
Its elaboration is the check that B0's conclusion is the type of the `hCor47` binder of
`g34_amended_rank_actual_of_Cor47`. Source:
`G34ActualS2.g34_amended_rank_actual_of_Cor47`, `g34_top_hCor47_of_h46_units`; G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 and Corollary 4.7, and §8.2, Proposition 8.5 (citation
not checked against the text). -/
public theorem g34_amended_rank_actual_of_h46_units
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (y : Prop46.SchoenDual Prop46.canonicalSignedFrame)
    (hpair : ∀ s (hv : 2 * Prop46.tailHalfDegree s +
        2 * (Prop46.complementDimension s - Prop46.tailHalfDegree s) =
        2 * Prop46.complementDimension s),
      (cupProductOf (Prop46.complementProduct s).X).cupC hv
        (Prop46.framedTail s (Prop46.canonicalSignedFrame.vectors s)) (y.value s) ≠ 0)
    (hinv : Prop46.PulledCoupledInvariant Prop46.canonicalSignedFrame Prop46.markedMilneData) :
    ∃ (q : ℚ) (hq : q ≠ 0)
      (hcells : G34RetainedMarkNonchoice.CellsReadsSlitForm G34ActualJointMark.jointAppendixCells q)
      (limitPeriod : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ))
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ]
          (Fin (4 ^ 2) → ℂ))
      (ψ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ))
      (columns : Fin 17 → (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ))
      (e : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ)),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed
        (G34RetainedMarkNonchoice.jointRetainedMarkScaled hq)
        (G34JointPeriodScaled.jointPeriodScaled hq hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e ∧
      ∃ t ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
          (g34UnitGerm : Set (Fin 17 → ℂ)),
        Module.finrank ℂ (LinearMap.range
          (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hq hcells) t :
            (Fin 17 → ℂ) →ₗ[ℂ] (Fin (4 ^ 2) → ℂ))) =
          4 ^ 2 :=
  G34ActualS2.g34_amended_rank_actual_of_Cor47 principalPath
    (g34_top_hCor47_of_h46_units y hpair hinv)

#print axioms g34_top_hCor47_of_h46_units
#print axioms g34_amended_rank_actual_of_h46_units

end HodgeLean.Foundations.Program.G34Native
