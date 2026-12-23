module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalContinuous
public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalValue

@[expose] public section

/-! # Distinct normal coordinates and level points have distinct shifts -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The horizontal strip is injective in both its normal coordinate and its
actual level point. The retained radius prevents circle-period aliasing.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
theorem regularLevel_horizontalShift_injective
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m) :
    Function.Injective (fun a : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ R.horizontalShift a.1 a.2) := by
  intro a b he
  have ha := abs_lt.mpr a.1.property
  have hb := abs_lt.mpr b.1.property
  have haR : |(a.1 : ℝ)| < R.radius := by linarith [R.radius_pos]
  have hbR : |(b.1 : ℝ)| < R.radius := by linarith [R.radius_pos]
  have hv := congrArg (integralPrimitiveCircleMap θ hint p₀) he
  rw [regularLevel_horizontalShift_circle_value R hint a.2 haR,
    regularLevel_horizontalShift_circle_value R hint b.2 hbR] at hv
  have hia : R.value + (a.1 : ℝ) ∈ Ico (R.value - 1 / 2) (R.value - 1 / 2 + 1) := by
    obtain ⟨ha0, ha1⟩ := a.1.property
    constructor <;> linarith [R.radius_le]
  have hib : R.value + (b.1 : ℝ) ∈ Ico (R.value - 1 / 2) (R.value - 1 / 2 + 1) := by
    obtain ⟨hb0, hb1⟩ := b.1.property
    constructor <;> linarith [R.radius_le]
  have hx : (a.1 : ℝ) = (b.1 : ℝ) := by
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico hia hib).mp hv
    linarith
  obtain ⟨hay, haball⟩ := regularLevel_horizontalChart_spec R a.2
  obtain ⟨hby, hbball⟩ := regularLevel_horizontalChart_spec R b.2
  have hy : (a.2 : T) = (b.2 : T) :=
    flat_horizontal_shift_injective (R.horizontalChart a.2) (R.horizontalChart b.2)
      hay hby R.radius_pos haball hbball ha (by simpa [RegularLevelComponents.horizontalShift, hx] using he)
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

end HodgeLean.Foundations.Program.G34Native
