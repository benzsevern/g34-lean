module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCompactIdentification
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- Endpoint transport in the retained piecewise slit family.
Source: the selector in `CurvePeriodContinuationChecks` and compact reference identification. -/
-- choice-def: Choose one reference identification per slit parameter for endpoint cancellation.
noncomputable def retainedPeriodMove
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    ∀ {b c : boundary_punctured 17},
      Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C := by
  intro t D b c _
  let E := fun u ↦ ((markedPlumbingTransportedCompactIdentification e he u).choose_spec).choose
  exact (E (t b)).symm.trans (E (t c))

example
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    ∀ {b c : boundary_punctured 17},
      Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C :=
  @retainedPeriodMove e he r hmem

end HodgeLean.Foundations.Program.G34Native
