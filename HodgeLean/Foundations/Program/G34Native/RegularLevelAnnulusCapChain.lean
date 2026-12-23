module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSquare
public import HodgeLean.Foundations.Program.G34Native.SingularSquareWindingCap

@[expose] public section

/-! # The winding cap on each actual retained annulus -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The actual winding cap of the retained annular square is its reversed
right side, with the original integer normalization and cap convention.
Source: Hatcher, Algebraic Topology, §3.3, cap formula. -/
theorem regularLevel_annulusSquare_cap (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) :
    Simplicial.cap ℤ 1 1
        (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1
        (singularSquareChain (R.annulusSquare hint i)) =
      Simplicial.chainOfSimplex ℤ
        (b3Rest2_pathSimplex (singularSquareRightReverse (R.annulusSquare hint i))) := by
  apply singularSquare_winding_cap _ _ R.value (R.radius / 4)
    (by linarith [R.radius_pos]) (by linarith [R.radius_le])
  intro a
  change integralPrimitiveCircleMap θ hint p₀
    (R.annulus hint i (R.squareNormal a.1, _)) = _
  rw [regularLevel_annulus_circle_value]
  congr 1
  change R.value + (-(R.radius / 4) + (R.radius / 2) * (a.1 : ℝ)) = _
  ring

end HodgeLean.Foundations.Program.G34Native
