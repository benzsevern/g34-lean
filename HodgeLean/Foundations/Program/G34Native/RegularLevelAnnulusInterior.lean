module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusPointCycles

@[expose] public section

/-! # Connected interiors of the retained annular squares -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The actual annulus with its two boundary circles omitted. -/
def RegularLevelComponents.annulusInterior (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) : C(↥(Ioo (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle, T) :=
  (R.annulus hint i).comp
    ⟨fun a ↦ (⟨(a.1 : ℝ), a.1.2.1.le, a.1.2.2.le⟩, a.2), by fun_prop⟩

/-- The annular interior is connected through the retained actual parametrization.
Source: Hatcher, Algebraic Topology, §1.1, products and images of connected spaces. -/
theorem regularLevel_annulusInterior_preconnected (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) : IsPreconnected (range (R.annulusInterior hint i)) := by
  letI : PreconnectedSpace ↥(Ioo (-(R.radius / 4)) (R.radius / 4)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo _ _).isPreconnected
  exact isPreconnected_range (R.annulusInterior hint i).continuous

end HodgeLean.Foundations.Program.G34Native
