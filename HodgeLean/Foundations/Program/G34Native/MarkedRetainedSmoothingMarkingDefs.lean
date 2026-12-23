module

public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothing
public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarkingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenMark
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenMarkChecks
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
public import HodgeLean.Foundations.Program.G34Native.MarkedLeftFrameRange

@[expose] public section

noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.RetainedSmoothingMarking

/-- View the overlap point as a point of the retained positive slit.
Source: G34 v1.5, §8.1, Lemma 8.2, for the local powered base (checked against source). -/
def forgetUnit (t : marked_smoothing_domain MarkedPrintedUnitSlit.chart) :
    marked_smoothing_domain retainedSmoothingW :=
  ⟨t.val, t.property.1.1, t.property.2⟩

example (t : marked_smoothing_domain MarkedPrintedUnitSlit.chart) :
    (forgetUnit t).val = t.val := rfl

/-- The two charts select the same cover on the overlap.
Source: G34 v1.5, §8.1, Lemma 8.2, for the local powered base (checked against source). -/
theorem selector_forgetUnit (t : marked_smoothing_domain MarkedPrintedUnitSlit.chart) :
    retainedSmoothingSelector (forgetUnit t) = MarkedPrintedUnitSlit.select t := rfl

/-- The normalized printed coordinates on the entire retained positive slit.
Source: G34 v1.5, §8.2, embedding convention immediately before Lemma 8.3 (checked against source). -/
def mark (t : marked_smoothing_domain retainedSmoothingW) :
    ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector t)).W.J.baseChange ℂ)
          (hp_embed QuadraticAlgebra.omega)) :=
  (MarkedFullSlitMarking.positiveMark (s := retainedSmoothingSelector) t).trans
    (LinearEquiv.ofEq _ _ (congrArg _ MarkedActualEigenTransport.actualEigenMark_reference_eigenvalue_eq.symm))

example : mark retainedSmoothingReference 0 = 0 := map_zero _

open MarkedPrintedUnitSlit (select)
local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "lambda" => (2 * hp_embed g34b_ω + 1)

/-- The principal-lift path class from the assembled reference to a point of the common base.
Source: G34 v1.5, §8.1, Lemma 8.2, for the local powered base (checked against source). -/
def principalPath (z₀ : Fin 17 → ℍ) (b : B) :
    o (boundary_cover 17 z₀) ⟶ o b :=
  Path.Homotopic.Quotient.mk
    (((PathConnectedSpace.somePath z₀ (boundary_principalLift b)).map
      (boundary_cover 17).continuous).cast rfl (boundary_cover_principalLift b).symm)

example (b : B) :
    o (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)) ⟶ o b :=
  principalPath (fun _ ↦ markedRootPlumbingReference) b

/-- The path class is the projection of the chosen upper half-plane path.
Source: G34 v1.5, §8.1, Lemma 8.2, for the local powered base (checked against source). -/
theorem principalPath_eq (z₀ : Fin 17 → ℍ) (b : B) :
    principalPath z₀ b = Path.Homotopic.Quotient.mk
      (((PathConnectedSpace.somePath z₀ (boundary_principalLift b)).map
        (boundary_cover 17).continuous).cast rfl (boundary_cover_principalLift b).symm) :=
  rfl

/-- At radius one the assembled point agrees with the printed point before selecting the cover.
Source: G34 v1.5, §8.1, Lemma 8.2, for the local powered base (checked against source). -/
theorem chartPoint_eq_point (A : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hr : A.radius = markedRootPlumbingRadius)
    (b : B) (hb : ∀ j, 0 < (b.val j).re) :
    MarkedFullSlitMarking.chartPoint A b hb = MarkedPrintedUnitSlit.point b hb := by
  apply Subtype.ext
  funext j
  change (A.radius : ℂ) * b.val j = (markedRootPlumbingRadius : ℂ) * b.val j
  rw [hr]

/-- The prescribed positive reference coordinates in the diagonal scalar convention.
Source: G34 v1.5, §8.2, embedding convention immediately before Lemma 8.3 (checked against source). -/
def referenceMark (A : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select) :
    (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] (marked_diagonal_operator A).eigenspace lambda :=
  (marked_root_limit_left_mark A).trans
    (LinearEquiv.ofEq _ _
      (congrArg _ MarkedActualEigenTransport.actualEigenMark_reference_eigenvalue_eq))

example (A : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select) :
    referenceMark A 0 = 0 := map_zero _

#print axioms forgetUnit
#print axioms selector_forgetUnit
#print axioms mark
#print axioms principalPath
#print axioms principalPath_eq
#print axioms chartPoint_eq_point
#print axioms referenceMark

end HodgeLean.Foundations.Program.G34Native.RetainedSmoothingMarking
