module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveCircleMap

@[expose] public section

/-! # The actual loops of retained periodic level components -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

def RegularLevelComponents.loop (R : RegularLevelComponents θ p₀) (i : Fin R.count) :
    b3_SmoothLoop ℂ T := b3Unimod_loop (R.vertical i) (R.periodic i)

/-- Normalizing the period of a component to one preserves its actual image. -/
theorem regularLevel_loop_range (R : RegularLevelComponents θ p₀) (i : Fin R.count) :
    range (R.loop i).1 = range (R.curve i) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨R.period i * s, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s / R.period i, ?_⟩
    change R.curve i (R.period i * (s / R.period i)) = R.curve i s
    congr 1
    field_simp [ne_of_gt (R.period_pos i)]

/-- The retained smooth loops cover exactly the fibre of the actual
circle-valued primitive at the retained value. -/
theorem regularLevel_loop_fibre_cover
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (R : RegularLevelComponents θ p₀) :
    (⋃ i, range (R.loop i).1) =
      (integralPrimitiveCircleMap θ hint p₀) ⁻¹' {(R.value : UnitAddCircle)} := by
  simp_rw [regularLevel_loop_range]
  rw [R.cover, integralPrimitiveCircleMap_fibre]

end HodgeLean.Foundations.Program.G34Native
