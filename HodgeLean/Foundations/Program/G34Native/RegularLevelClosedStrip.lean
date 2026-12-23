module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalInjective

@[expose] public section

/-! # Embedded compact horizontal strips along the actual level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Restricting horizontal displacement to the retained quarter-radius
produces an actual embedded compact strip along the whole regular fibre.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates;
compact injective maps into Hausdorff spaces. -/
theorem regularLevel_closedHorizontalStrip_embedding
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m) :
    Topology.IsClosedEmbedding
      (fun a : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) ×
        ↥(b3Unimod_L θ p₀ R.value) ↦ R.horizontalShift a.1 a.2) := by
  let L := b3Unimod_L θ p₀ R.value
  let D := ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × ↥L
  let E := ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) × ↥L
  let ι : D → E := fun a ↦ (⟨a.1, by
    obtain ⟨ha, hb⟩ := a.1.property
    constructor <;> linarith [R.radius_pos]⟩, a.2)
  have hι : Continuous ι :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hc : Continuous (fun a : D ↦ R.horizontalShift a.1 a.2) :=
    (regularLevel_horizontalShift_continuous R).comp hι
  have hi : Function.Injective (fun a : D ↦ R.horizontalShift a.1 a.2) := by
    intro a b hab
    have hh : ι a = ι b := (regularLevel_horizontalShift_injective R hint) hab
    exact Prod.ext (Subtype.ext (congrArg (fun c : E ↦ (c.1 : ℝ)) hh))
      (congrArg (fun c : E ↦ c.2) hh)
  letI : CompactSpace ↥L := isCompact_iff_compactSpace.mp
    (b3Unimod_isClosed_level hint (by simp) p₀ R.value).isCompact
  exact hc.isClosedEmbedding hi

end HodgeLean.Foundations.Program.G34Native
