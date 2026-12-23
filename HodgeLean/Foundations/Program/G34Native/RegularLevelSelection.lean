module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelComponents

@[expose] public section

/-! # A retained regular level transverse to finitely many test loops -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- A regular value can be selected while retaining the periodic components,
their flat charts and regularity along every specified test loop.
Source: the regular-value construction in `b3Unimod_level`; Sard's theorem
in one real dimension and the finiteness of the zeros of a holomorphic form. -/
theorem regularLevelComponents_transverse_exists
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T] [T2Space T] [CompactSpace T]
    (θ : b3_HolForm ℂ T) (hθ : θ ≠ 0)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (D : Finset (b3_SmoothLoop ℂ T)) :
    ∃ R : RegularLevelComponents θ p₀, ∀ δ ∈ D, ∀ t : ℝ,
      δ.1 t ∈ b3Unimod_L θ p₀ R.value →
        (θ.1 ⟨δ.1 t, b3_velocity ℂ T δ.1 t⟩).re ≠ 0 := by
  classical
  let e : Fin D.card ≃ D := D.equivFin.symm
  let F : Fin D.card → ℝ → ℝ := fun j t ↦
    b3Unimod_f θ p₀ ((e j).1.1 0) +
      (∫ s in (0 : ℝ)..t, b3Unimod_X θ (e j).1 s).re
  let F' : Fin D.card → ℝ → ℝ := fun j t ↦ (b3Unimod_X θ (e j).1 t).re
  have hF : ∀ j t, HasDerivAt (F j) (F' j t) t := fun j t ↦
    (b3Unimod_hasDerivAt_lift θ (e j).1 t).const_add _
  have hZ : (b3Unimod_Z θ).Finite := b3Unimod_Z_finite (by simp) hθ
  let A : Set ℝ := ⋃ z ∈ b3Unimod_Z θ, range fun m : ℤ ↦ b3Unimod_f θ p₀ z - m
  have hA : A.Countable := hZ.countable.biUnion fun z _ ↦ countable_range _
  obtain ⟨c, hcA, hreg⟩ := b3Unimod_exists_regular F F' hF hA
  have hLZ : ∀ y ∈ b3Unimod_L θ p₀ c, y ∉ b3Unimod_Z θ := by
    rintro y ⟨m, hm⟩ hyZ
    exact hcA (mem_biUnion hyZ ⟨m, by dsimp; linarith⟩)
  obtain ⟨R, hRc⟩ := regularLevelComponents_of_no_zeros θ hint p₀ c hLZ
  refine ⟨R, ?_⟩
  intro δ hδ t ht
  rw [hRc] at ht
  let j := e.symm ⟨δ, hδ⟩
  have hej : (e j).1 = δ := by simp [j]
  obtain ⟨hXf, hδf⟩ := b3Unimod_X_fract θ δ t
  change (b3Unimod_X θ δ t).re ≠ 0
  rw [← hXf]
  rw [← hδf] at ht
  obtain ⟨m, hm⟩ := (b3Unimod_level_iff θ δ hint p₀ c _).1 ht
  have hr := hreg j (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ m
    (by simp only [F, hej]; exact hm)
  simpa only [F', hej] using hr

end HodgeLean.Foundations.Program.G34Native
