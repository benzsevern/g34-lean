module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedPeriodComparison

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- Identify the selected cover with the cover at its printed slit index.
Source: `markedPlumbingSelectedCover`. -/
theorem markedPlumbingSelectedCover_eq (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    markedPlumbingSelectedCover e he t =
      markedPrintedGeometricPrymFamily.cover (markedPlumbingSlitIndex e he t) :=
  rfl

set_option maxHeartbeats 400000 in
private theorem markedPlumbing_retainedPeriodOperatorInputs_aux
    {B : Type*} (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : B → ↥(Slit e)) :
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    let S := fun b ↦ markedPlumbingSelectedCover e he (t b)
    ∀ b, ∃ M : b3_periodLattice ℂ (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (S b).C,
      ∀ g x, M (curvePeriodLinearAction (D b) g x) = curvePeriodAction (S b) g (M x) := by
  intro D S b
  have comparison := markedPlumbing_retainedPeriodComparison e he (t b)
  dsimp only at comparison
  refine Exists.elim comparison ?_
  intro E hE
  exact ⟨retainedCoverPeriodMark (C := D b) (D := S b) E, hE.2.1⟩

set_option maxHeartbeats 400000 in
/-- Supply the slit marking and its deck-action equation for the flat period operators.
Source: `markedPlumbing_retainedPeriodComparison`. -/
theorem markedPlumbing_retainedPeriodOperatorInputs
    {B : Type*} (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : B → ↥(Slit e)) :
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    let S := fun b ↦ markedPlumbingSelectedCover e he (t b)
    ∀ b, ∃ M : b3_periodLattice ℂ (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (S b).C,
      ∀ g x, M (curvePeriodLinearAction (D b) g x) = curvePeriodAction (S b) g (M x) :=
  markedPlumbing_retainedPeriodOperatorInputs_aux e he t

#print axioms markedPlumbingSelectedCover_eq
#print axioms markedPlumbing_retainedPeriodOperatorInputs

end HodgeLean.Foundations.Program.G34Native
