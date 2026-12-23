module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSquare
public import HodgeLean.Foundations.Program.G34Native.SingularSquareRelativeCycle

@[expose] public section

/-! # Local two-cycles throughout the interior of each annulus -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The actual annular square is a local two-cycle at every interior normal
coordinate, including the periodic seam and the common triangle diagonal.
Source: Hatcher, Algebraic Topology, §2.1, relative singular chains. -/
theorem regularLevel_annulusSquare_point_cycle (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (n : ↥(Icc (-(R.radius / 4)) (R.radius / 4)))
    (hn : (n : ℝ) ∈ Ioo (-(R.radius / 4)) (R.radius / 4)) (z : UnitAddCircle) :
    let y := R.annulus hint i (n, z)
    (((relativeChainFunctor ℤ).obj (pointComplementPair y)).sc 2).g.hom
      (((relativeChainProjection ℤ (pointComplementPair y)).f 2).hom
        (singularSquareChain (R.annulusSquare hint i))) = 0 := by
  apply singularSquare_relative_cycle _ _ (regularLevel_annulusSquare_seam R hint i)
  · intro t he
    have h := regularLevel_annulus_injective R hint i he
    have h' := congrArg (fun a : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle ↦
      (a.1 : ℝ)) h
    change -(R.radius / 4) + (R.radius / 2) * 1 = (n : ℝ) at h'
    linarith [hn.2]
  · intro t he
    have h := regularLevel_annulus_injective R hint i he
    have h' := congrArg (fun a : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle ↦
      (a.1 : ℝ)) h
    change -(R.radius / 4) + (R.radius / 2) * 0 = (n : ℝ) at h'
    linarith [hn.1]

end HodgeLean.Foundations.Program.G34Native
