module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelClosedStrip
public import HodgeLean.Foundations.Program.G34Native.RegularLevelCircleInjective

@[expose] public section

/-! # Actual compact annuli around retained regular-level components -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The annular parametrization obtained by actual horizontal displacement
of the specified periodic component.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
def RegularLevelComponents.annulus (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) :
    C(↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle, T) :=
  ⟨fun a ↦ R.horizontalShift a.1 (R.levelCircle i a.2),
    (regularLevel_closedHorizontalStrip_embedding R hint).continuous.comp
      (continuous_fst.prodMk ((R.levelCircle i).continuous.comp continuous_snd))⟩

/-- The compact annulus has no self-identifications beyond the circle
parameter already present in its domain. -/
theorem regularLevel_annulus_injective (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) : Function.Injective (R.annulus hint i) := by
  intro a b he
  let D := ↥(Icc (-(R.radius / 4)) (R.radius / 4))
  let L := ↥(b3Unimod_L θ p₀ R.value)
  have hh : (a.1, R.levelCircle i a.2) = (b.1, R.levelCircle i b.2) :=
    (regularLevel_closedHorizontalStrip_embedding R hint).injective he
  exact Prod.ext (congrArg (fun c : D × L ↦ c.1) hh)
    (regularLevel_levelCircle_injective R i (congrArg (fun c : D × L ↦ c.2) hh))

end HodgeLean.Foundations.Program.G34Native
