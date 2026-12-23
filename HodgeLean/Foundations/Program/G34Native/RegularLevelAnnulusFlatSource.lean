module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusFlat

@[expose] public section

/-! # The specified annular slices remain in their retained flat charts -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- At a fixed periodic parameter every retained normal slice lies in the
chosen flat chart and has precisely that normal coordinate.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
theorem regularLevel_annulus_flat_source
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (t : ℝ)
    (n : ↥(Icc (-(R.radius / 4)) (R.radius / 4))) :
    let Fl := R.horizontalChart (R.levelCircle i (t : UnitAddCircle))
    R.annulus hint i (n, (t : UnitAddCircle)) ∈ Fl.F.source ∧
      Fl.F (R.annulus hint i (n, (t : UnitAddCircle))) =
        Fl.F (R.curve i (R.period i * t)) + ((n : ℝ) : ℂ) := by
  intro Fl
  obtain ⟨hs, hball⟩ := regularLevel_horizontalChart_spec R
    (R.levelCircle i (t : UnitAddCircle))
  have hnorm : ‖((n : ℝ) : ℂ)‖ ≤ R.radius / 4 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr n.property
  have ht : Fl.F (R.curve i (R.period i * t)) + ((n : ℝ) : ℂ) ∈ Fl.F.target := by
    apply hball
    change dist (Fl.F (R.curve i (R.period i * t)) + ((n : ℝ) : ℂ))
      (Fl.F (R.curve i (R.period i * t))) < R.radius
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith [R.radius_pos]
  have he := (regularLevel_annulus_flat_formula R hint i t).self_of_nhds n
  simp only [sub_self, Complex.ofReal_zero, mul_zero, sub_zero] at he
  rw [he]
  exact ⟨Fl.F.map_target ht, Fl.F.right_inv ht⟩

end HodgeLean.Foundations.Program.G34Native
