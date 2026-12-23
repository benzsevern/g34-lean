module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusValue
public import HodgeLean.Foundations.Program.G34Native.SingularSquareChainFaces

@[expose] public section

/-! # A singular square parametrizing each retained annulus -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The normal coordinate traverses the whole retained compact strip. -/
def RegularLevelComponents.squareNormal (R : RegularLevelComponents θ p₀) :
    C(unitInterval, ↥(Icc (-(R.radius / 4)) (R.radius / 4))) :=
  ⟨fun t ↦ ⟨-(R.radius / 4) + (R.radius / 2) * (t : ℝ), by
      constructor <;> nlinarith [t.property.1, t.property.2, R.radius_pos]⟩,
    by fun_prop⟩

/-- The actual annulus, cut at its specified periodic parameter zero. -/
def RegularLevelComponents.annulusSquare (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) : C(unitInterval × unitInterval, T) :=
  (R.annulus hint i).comp
    ⟨fun a ↦ (R.squareNormal a.1, ((a.2 : ℝ) : UnitAddCircle)), by fun_prop⟩

/-- The top and bottom edges agree as singular paths, so their boundary
contributions cancel before passage to homology. -/
theorem regularLevel_annulusSquare_seam (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) :
    singularSquareTop (R.annulusSquare hint i) =
      singularSquareBottom (R.annulusSquare hint i) := by
  ext t
  change R.annulus hint i (R.squareNormal t, ((1 : ℝ) : UnitAddCircle)) =
    R.annulus hint i (R.squareNormal t, ((0 : ℝ) : UnitAddCircle))
  simp only [AddCircle.coe_period, AddCircle.coe_zero]

end HodgeLean.Foundations.Program.G34Native
