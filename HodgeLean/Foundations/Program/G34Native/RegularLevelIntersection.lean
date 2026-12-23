module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelLoops
public import HodgeLean.Foundations.Program.G34Native.RegularLevelSelection

@[expose] public section

/-! # The intersection formula for the retained level components -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual retained level components compute real periods by their total
oriented intersection, with their original positive periods.
Source: Farkas–Kra, Riemann Surfaces, 2nd ed., GTM 71, Ch. III;
the signed real-degree calculation `b3Unimod_degree`. -/
theorem regularLevel_intersection_sum
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T] [T2Space T]
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (R : RegularLevelComponents θ p₀) (δ : b3_SmoothLoop ℂ T)
    (htr : ∀ t : ℝ, δ.1 t ∈ b3Unimod_L θ p₀ R.value →
      (θ.1 ⟨δ.1 t, b3_velocity ℂ T δ.1 t⟩).re ≠ 0) :
    (∀ i, b3_Transverse ℂ (R.loop i) δ) ∧
      ((∑ i, b3_intersection ℂ (R.loop i) δ : ℤ) : ℝ) = (b3_period ℂ T δ θ).re := by
  obtain ⟨htrans, hfin, hsum⟩ := b3Unimod_sum_intersection R.vertical R.period_pos
    R.periodic R.injective_period R.disjoint R.cover δ htr
  refine ⟨htrans, ?_⟩
  obtain ⟨n₀, hn₀⟩ := hint δ
  let g : ℝ → ℝ := fun t ↦ b3Unimod_f θ p₀ (δ.1 0) +
    (∫ s in (0 : ℝ)..t, b3Unimod_X θ δ s).re - R.value
  have hg : ∀ t, HasDerivAt g (b3Unimod_X θ δ t).re t := fun t ↦
    ((b3Unimod_hasDerivAt_lift θ δ t).const_add _).sub_const R.value
  have hg' : Continuous fun t ↦ (b3Unimod_X θ δ t).re :=
    Complex.continuous_re.comp (b3Unimod_X_continuous θ δ)
  have hgper : ∀ t, g (t + 1) = g t + n₀ := by
    intro t
    simp only [g]
    rw [b3Unimod_lift_add_one, hn₀]
    ring
  have hset : {t | t ∈ Ico (0 : ℝ) 1 ∧ δ.1 t ∈ b3Unimod_L θ p₀ R.value} =
      {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ m : ℤ, g t = m} := by
    ext t
    simp only [mem_setOf_eq]
    rw [b3Unimod_level_iff θ δ hint p₀ R.value t]
    constructor
    · rintro ⟨h1, m, hm⟩
      exact ⟨h1, m, by dsimp only [g]; linarith⟩
    · rintro ⟨h1, m, hm⟩
      exact ⟨h1, m, by dsimp only [g] at hm; linarith⟩
  have hregd : ∀ t ∈ Icc (0 : ℝ) 1, (∃ m : ℤ, g t = m) →
      (b3Unimod_X θ δ t).re ≠ 0 := by
    rintro t _ ⟨m, hm⟩
    apply htr t
    apply (b3Unimod_level_iff θ δ hint p₀ R.value t).mpr
    exact ⟨m, by dsimp only [g] at hm; linarith⟩
  rw [hset] at hfin hsum
  have hdeg := b3Unimod_degree hg hg' hgper hregd hfin
  have he : ∑ i, b3_intersection ℂ (R.loop i) δ = n₀ :=
    hsum.trans hdeg
  rw [he, hn₀]

end HodgeLean.Foundations.Program.G34Native
