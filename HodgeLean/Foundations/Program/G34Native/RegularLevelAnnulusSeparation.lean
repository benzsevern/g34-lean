module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulus

@[expose] public section

/-! # Embedded and disjoint annuli around the retained level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The actual compact annular parametrization is a closed embedding. -/
theorem regularLevel_annulus_embedding (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) : Topology.IsClosedEmbedding (R.annulus hint i) :=
  (R.annulus hint i).continuous.isClosedEmbedding (regularLevel_annulus_injective R hint i)

/-- Every point of the circle component belongs to its original trajectory. -/
theorem regularLevel_levelCircle_mem_range (R : RegularLevelComponents θ p₀)
    (i : Fin R.count) (z : UnitAddCircle) :
    (R.levelCircle i z : T) ∈ range (R.curve i) := by
  refine Quotient.inductionOn z ?_
  intro t
  exact ⟨R.period i * t, rfl⟩

/-- Annuli from distinct retained components have disjoint actual images.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
theorem regularLevel_annuli_disjoint (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m) :
    Pairwise fun i j ↦ Disjoint (range (R.annulus hint i)) (range (R.annulus hint j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨a, rfl⟩ ⟨b, he⟩
  let D := ↥(Icc (-(R.radius / 4)) (R.radius / 4))
  let L := ↥(b3Unimod_L θ p₀ R.value)
  have hh : (b.1, R.levelCircle j b.2) = (a.1, R.levelCircle i a.2) :=
    (regularLevel_closedHorizontalStrip_embedding R hint).injective he
  have hp : (R.levelCircle j b.2 : T) = (R.levelCircle i a.2 : T) :=
    congrArg (fun c : D × L ↦ (c.2 : T)) hh
  exact Set.disjoint_left.mp (R.disjoint hij)
    (regularLevel_levelCircle_mem_range R i a.2)
    (hp ▸ regularLevel_levelCircle_mem_range R j b.2)

end HodgeLean.Foundations.Program.G34Native
