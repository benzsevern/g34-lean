module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelCircleComponents

@[expose] public section

/-! # Injective circle parametrizations of retained level components -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained least period makes the actual circle component injective.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, periodic trajectories. -/
theorem regularLevel_levelCircle_injective
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (i : Fin R.count) : Function.Injective (R.levelCircle i) := by
  intro z w he
  let a := AddCircle.equivIco (1 : ℝ) 0 z
  let b := AddCircle.equivIco (1 : ℝ) 0 w
  have ha : ((a : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hb : ((b : ℝ) : UnitAddCircle) = w := AddCircle.coe_equivIco
  have ha0 : 0 ≤ (a : ℝ) := a.property.1
  have hb0 : 0 ≤ (b : ℝ) := b.property.1
  have ha1 : (a : ℝ) < 1 := by simpa using a.property.2
  have hb1 : (b : ℝ) < 1 := by simpa using b.property.2
  have hc : R.curve i (R.period i * (a : ℝ)) =
      R.curve i (R.period i * (b : ℝ)) := by
    have hh := congrArg Subtype.val he
    rw [← ha, ← hb] at hh
    exact hh
  have hab := R.injective_period i
    ⟨mul_nonneg (R.period_pos i).le ha0, by nlinarith [R.period_pos i]⟩
    ⟨mul_nonneg (R.period_pos i).le hb0, by nlinarith [R.period_pos i]⟩ hc
  have heq : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ (ne_of_gt (R.period_pos i)) hab
  exact ha.symm.trans ((congrArg (fun t : ℝ ↦ (t : UnitAddCircle)) heq).trans hb)

end HodgeLean.Foundations.Program.G34Native
