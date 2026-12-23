module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelLoops

@[expose] public section

/-! # Actual circle parametrizations into the retained level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The periodic component, viewed on the circle, still takes values in the
specified real-primitive level. -/
theorem regularLevel_circleComponent_mem (R : RegularLevelComponents θ p₀)
    (i : Fin R.count) (z : UnitAddCircle) :
    b3Rest2_circ (R.loop i) z ∈ b3Unimod_L θ p₀ R.value := by
  refine Quotient.inductionOn z ?_
  intro t
  rw [← b3Rest2_circ_apply, ← R.cover]
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [← regularLevel_loop_range]
  exact ⟨t, rfl⟩

/-- The actual normalized circle component with codomain restricted to its
specified regular level.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, periodic trajectories. -/
def RegularLevelComponents.levelCircle (R : RegularLevelComponents θ p₀)
    (i : Fin R.count) : C(UnitAddCircle, ↥(b3Unimod_L θ p₀ R.value)) :=
  ⟨fun z ↦ ⟨b3Rest2_circ (R.loop i) z, regularLevel_circleComponent_mem R i z⟩,
    (b3Rest2_circ (R.loop i)).continuous.subtype_mk _⟩

@[simp] theorem regularLevel_levelCircle_apply (R : RegularLevelComponents θ p₀)
    (i : Fin R.count) (t : ℝ) :
    (R.levelCircle i (t : UnitAddCircle) : T) = R.curve i (R.period i * t) := rfl

end HodgeLean.Foundations.Program.G34Native
