module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusTestClass
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusInterior
public import HodgeLean.Foundations.Program.G34Native.SingularSurfaceChainConstancy

@[expose] public section

/-! # Positive local classes throughout every retained annulus -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The one normalized test point determines the annular square's local
class throughout its connected interior, including its seam and diagonal.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.26. -/
theorem regularLevel_annulusSquare_interior_class
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (n : ↥(Icc (-(R.radius / 4)) (R.radius / 4)))
    (hn : (n : ℝ) ∈ Ioo (-(R.radius / 4)) (R.radius / 4)) (z : UnitAddCircle) :
    let y := R.annulus hint i (n, z)
    (((relativeChainFunctor ℤ).obj (pointComplementPair y)).sc 2).moduleCatHomologyClass
      ⟨((relativeChainProjection ℤ (pointComplementPair y)).f 2).hom
        (singularSquareChain (R.annulusSquare hint i)),
          regularLevel_annulusSquare_point_cycle R hint i n hn z⟩ =
      b6m_surfaceLocalClass ℤ y := by
  intro y
  let U := range (R.annulusInterior hint i)
  have hc : ∀ x ∈ U, (((relativeChainFunctor ℤ).obj (pointComplementPair x)).sc 2).g.hom
      (((relativeChainProjection ℤ (pointComplementPair x)).f 2).hom
        (singularSquareChain (R.annulusSquare hint i))) = 0 := by
    rintro x ⟨⟨m, u⟩, rfl⟩
    exact regularLevel_annulusSquare_point_cycle R hint i
      ⟨m, m.2.1.le, m.2.2.le⟩ m.2 u
  let b := hga_triangleRetraction 0
  have hb : ∀ j, b.weights j = 1 / 3 := hga_triangleRetraction_zero_weights
  let x₀ := (R.annulusSquare hint i).comp singularSquareFirstCoordinates b
  have hnorm : (R.squareNormal (singularSquareFirstCoordinates b).1 : ℝ) ∈
      Ioo (-(R.radius / 4)) (R.radius / 4) := by
    change -(R.radius / 4) + (R.radius / 2) * (b.weights 1 + b.weights 2) ∈ _
    rw [hb 1, hb 2]
    constructor <;> nlinarith [R.radius_pos]
  have hx₀ : x₀ ∈ U := by
    refine ⟨(⟨(R.squareNormal (singularSquareFirstCoordinates b).1 : ℝ), hnorm⟩,
      ((b.weights 1 : ℝ) : UnitAddCircle)), ?_⟩
    rfl
  have h₀ := regularLevel_annulusSquare_test_class R hint i b hb (hc x₀ hx₀)
  have hall := surface_two_chain_local_class_of_one_point
    (singularSquareChain (R.annulusSquare hint i)) U
    (regularLevel_annulusInterior_preconnected R hint i) hc x₀ hx₀ h₀
  have hy : y ∈ U := ⟨(⟨(n : ℝ), hn⟩, z), rfl⟩
  exact hall y hy

end HodgeLean.Foundations.Program.G34Native
