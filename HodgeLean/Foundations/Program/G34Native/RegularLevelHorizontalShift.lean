module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelComponents
public import HodgeLean.Foundations.Program.G34Native.FlatHorizontalInjective

@[expose] public section

/-! # Actual horizontal shifts from a retained regular level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- A specified flat chart of the retained uniform radius at a level point.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
def RegularLevelComponents.horizontalChart (R : RegularLevelComponents θ p₀)
    (y : b3Unimod_L θ p₀ R.value) : b3Unimod_Flat (by simp) θ :=
  (R.flat_charts y y.property).choose

/-- The chosen horizontal chart contains its specified level point and the
whole retained coordinate ball. -/
theorem regularLevel_horizontalChart_spec (R : RegularLevelComponents θ p₀)
    (y : b3Unimod_L θ p₀ R.value) :
    (y : T) ∈ (R.horizontalChart y).F.source ∧
      Metric.ball ((R.horizontalChart y).F y) R.radius ⊆ (R.horizontalChart y).F.target :=
  (R.flat_charts y y.property).choose_spec

/-- Horizontal displacement from an actual level point in its selected flat
chart. The uniform radius supplies its geometric domain.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
def RegularLevelComponents.horizontalShift (R : RegularLevelComponents θ p₀)
    (x : ℝ) (y : b3Unimod_L θ p₀ R.value) : T :=
  (R.horizontalChart y).F.symm ((R.horizontalChart y).F y + (x : ℂ))

/-- Zero horizontal displacement retains the original level point. -/
theorem regularLevel_horizontalShift_zero (R : RegularLevelComponents θ p₀)
    (y : b3Unimod_L θ p₀ R.value) : R.horizontalShift 0 y = y := by
  simp only [RegularLevelComponents.horizontalShift, Complex.ofReal_zero, add_zero]
  exact (R.horizontalChart y).F.left_inv (regularLevel_horizontalChart_spec R y).1

end HodgeLean.Foundations.Program.G34Native
