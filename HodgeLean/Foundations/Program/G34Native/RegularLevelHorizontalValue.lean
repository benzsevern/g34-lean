module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalShift
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveCircleMap

@[expose] public section

/-! # The actual circle-map value on horizontal level strips -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Short horizontal displacement changes the actual circle primitive by
exactly its real normal coordinate.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, local primitives. -/
theorem regularLevel_horizontalShift_circle_value
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (y : b3Unimod_L θ p₀ R.value) {x : ℝ} (hx : |x| < R.radius) :
    integralPrimitiveCircleMap θ hint p₀ (R.horizontalShift x y) =
      ((R.value + x : ℝ) : UnitAddCircle) := by
  let Fl := R.horizontalChart y
  obtain ⟨hy, hb⟩ := regularLevel_horizontalChart_spec R y
  have hw : Fl.F y + (x : ℂ) ∈ Metric.ball (Fl.F y) R.radius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hseg : segment ℝ (Fl.F y) (Fl.F y + (x : ℂ)) ⊆ Fl.F.target :=
    ((convex_ball (Fl.F y) R.radius).segment_subset
      (Metric.mem_ball_self R.radius_pos) hw).trans hb
  obtain ⟨m, hm⟩ := Fl.f_symm hint p₀ hy hseg
  simp only [add_sub_cancel_left, Complex.ofReal_re] at hm
  obtain ⟨n, hn⟩ := y.property
  have he : b3Unimod_f θ p₀ (R.horizontalShift x y) =
      R.value + x + ((n + m : ℤ) : ℝ) := by
    change b3Unimod_f θ p₀ (R.horizontalShift x y) - b3Unimod_f θ p₀ y = x + m at hm
    push_cast
    linarith
  change (b3Unimod_f θ p₀ (R.horizontalShift x y) : UnitAddCircle) = _
  rw [he, unitAddCircle_coe_add_int]

end HodgeLean.Foundations.Program.G34Native
