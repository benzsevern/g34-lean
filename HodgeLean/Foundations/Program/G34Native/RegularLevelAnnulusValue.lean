module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulus

@[expose] public section

/-! # Exact normal coordinates and central fibres of the retained annuli -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The circle primitive on an actual annulus is its real normal coordinate
plus the retained level value. -/
theorem regularLevel_annulus_circle_value (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count)
    (a : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle) :
    integralPrimitiveCircleMap θ hint p₀ (R.annulus hint i a) =
      ((R.value + (a.1 : ℝ) : ℝ) : UnitAddCircle) := by
  apply regularLevel_horizontalShift_circle_value
  have hx := abs_le.mpr a.1.property
  linarith [R.radius_pos]

/-- The central circle of the annulus is the retained component itself. -/
theorem regularLevel_annulus_centre (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x : ↥(Icc (-(R.radius / 4)) (R.radius / 4)))
    (hx : (x : ℝ) = 0) (z : UnitAddCircle) :
    R.annulus hint i (x, z) = (R.levelCircle i z : T) := by
  change R.horizontalShift x (R.levelCircle i z) = _
  rw [hx, regularLevel_horizontalShift_zero]

/-- The supporting level meets the annulus exactly in its central circle.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, local primitives. -/
theorem regularLevel_annulus_level_iff (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count)
    (a : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle) :
    R.annulus hint i a ∈ b3Unimod_L θ p₀ R.value ↔ (a.1 : ℝ) = 0 := by
  rw [← integralPrimitiveCircleMap_fibre θ hint p₀ R.value]
  change integralPrimitiveCircleMap θ hint p₀ (R.annulus hint i a) =
    (R.value : UnitAddCircle) ↔ _
  rw [regularLevel_annulus_circle_value]
  obtain ⟨hx0, hx1⟩ := a.1.property
  have h1 : R.value + (a.1 : ℝ) ∈ Ico (R.value - 1 / 2) (R.value - 1 / 2 + 1) := by
    constructor <;> linarith [R.radius_le]
  have h0 : R.value ∈ Ico (R.value - 1 / 2) (R.value - 1 / 2 + 1) := by
    constructor <;> linarith
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h0]
  exact add_eq_left

end HodgeLean.Foundations.Program.G34Native
