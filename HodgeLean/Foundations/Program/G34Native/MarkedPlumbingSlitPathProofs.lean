module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPathDefs

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

theorem markedPlumbingSlitPath_reference_aux (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e) :
    let b₀ : ↥(Slit e) := ⟨1, h₁⟩
    let track (u : unitInterval) (j : Fin 20) :=
      MarkedPlumbingAtlasDefs.plumbingPosition
        (fun i ↦ (markedPlumbingSlitPath e h₁ b₀ u).val i ^ e i)
        j.val (MarkedPlumbingAtlasDefs.plumbingChain j)
    ∀ u j, track u j = track 0 j := by
  dsimp only
  intro u j
  have hpath (v : unitInterval) :
      (markedPlumbingSlitPath e h₁ ⟨1, h₁⟩ v).val = 1 := by
    change Path.segment (1 : Fin 17 → ℂ) 1 v = 1
    rw [Path.segment_same]
    rfl
  simp only [hpath]

end HodgeLean.Foundations.Program.G34Native
