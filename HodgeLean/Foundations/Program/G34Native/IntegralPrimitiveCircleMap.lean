module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelComponents

@[expose] public section

/-! # The circle-valued real primitive and its actual fibres -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

theorem unitAddCircle_coe_add_int (x : ℝ) (m : ℤ) :
    ((x + m : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  have hm : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, hm, add_zero]

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]

/-- The real primitive modulo its integer periods, as an actual continuous
circle-valued map.
Source: Forster, Lectures on Riemann Surfaces, §§19–21; `b3Unimod_f_local`. -/
def integralPrimitiveCircleMap (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) : C(T, UnitAddCircle) :=
  ⟨fun x ↦ (b3Unimod_f θ p₀ x : UnitAddCircle), by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨h, hc, -, hev⟩ := b3Unimod_f_local hint (by simp) p₀ x
    have hq : Continuous (fun t : ℝ ↦ (t : UnitAddCircle)) := continuous_quotient_mk'
    refine (hq.continuousAt.comp hc).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y ⟨m, hm⟩
    rw [hm, unitAddCircle_coe_add_int]
    rfl⟩

/-- The retained real-primitive level is precisely a fibre of the continuous
circle-valued map, with the same level value. -/
theorem integralPrimitiveCircleMap_fibre
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (c : ℝ) :
    (integralPrimitiveCircleMap θ hint p₀) ⁻¹' {(c : UnitAddCircle)} =
      b3Unimod_L θ p₀ c := by
  ext x
  change (b3Unimod_f θ p₀ x : UnitAddCircle) = (c : UnitAddCircle) ↔
    ∃ m : ℤ, b3Unimod_f θ p₀ x = c + m
  constructor
  · intro he
    have hz : ((b3Unimod_f θ p₀ x - c : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    linarith
  · rintro ⟨m, hm⟩
    rw [hm, unitAddCircle_coe_add_int]

end HodgeLean.Foundations.Program.G34Native
