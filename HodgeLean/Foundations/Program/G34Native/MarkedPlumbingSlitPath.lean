module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPathProofs

/-! Implication from membership of the all-ones reference in the marked slit
to normalization of its straight path. This fixes the reference branch track
for the configuration chart. -/

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- Each branch position along the reference slit path equals its initial position.
Source: Mathlib `Path.segment_same` applied to the path underlying `markedPlumbingSlitPath`. -/
theorem markedPlumbingSlitPath_reference (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e) :
    let b₀ : ↥(Slit e) := ⟨1, h₁⟩
    let track (u : unitInterval) (j : Fin 20) :=
      MarkedPlumbingAtlasDefs.plumbingPosition
        (fun i ↦ (markedPlumbingSlitPath e h₁ b₀ u).val i ^ e i)
        j.val (MarkedPlumbingAtlasDefs.plumbingChain j)
    ∀ u j, track u j = track 0 j :=
  markedPlumbingSlitPath_reference_aux e h₁

example (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e)
    (u : unitInterval) : markedPlumbingSlitPath e h₁ ⟨1, h₁⟩ u = ⟨1, h₁⟩ := by
  apply Subtype.ext
  change Path.segment (1 : Fin 17 → ℂ) 1 u = 1
  rw [Path.segment_same]
  rfl

end HodgeLean.Foundations.Program.G34Native
