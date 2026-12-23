module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusTriangleGerm
public import HodgeLean.Foundations.Program.G34Native.ChartAnnularLinearGerm
public import HodgeLean.Foundations.Program.G34Native.FlatChartOrientationClass
public import HodgeLean.Foundations.Program.G34Native.SingularSquareSupport

@[expose] public section

/-! # Normalization at one actual barycentric annular test point -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual annular square gives the positive complex generator at the
first triangle's barycentric test point, with the second triangle absent.
Source: Hatcher, Algebraic Topology, §3.3, the local simplex generator;
Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
theorem regularLevel_annulusSquare_test_class
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (b : StdSimplex ℝ (Fin 3)) (hb : ∀ j, b.weights j = 1 / 3)
    (hc : (((relativeChainFunctor ℤ).obj
        (pointComplementPair ((R.annulusSquare hint i).comp singularSquareFirstCoordinates b))).sc 2).g.hom
      (((relativeChainProjection ℤ
        (pointComplementPair ((R.annulusSquare hint i).comp singularSquareFirstCoordinates b))).f 2).hom
          (singularSquareChain (R.annulusSquare hint i))) = 0) :
    (((relativeChainFunctor ℤ).obj
        (pointComplementPair ((R.annulusSquare hint i).comp singularSquareFirstCoordinates b))).sc 2).moduleCatHomologyClass
        ⟨((relativeChainProjection ℤ
            (pointComplementPair ((R.annulusSquare hint i).comp singularSquareFirstCoordinates b))).f 2).hom
          (singularSquareChain (R.annulusSquare hint i)), hc⟩ =
      b6m_surfaceLocalClass ℤ ((R.annulusSquare hint i).comp singularSquareFirstCoordinates b) := by
  let σ := (R.annulusSquare hint i).comp singularSquareFirstCoordinates
  let y := σ b
  let Q := pointComplementPair y
  let Fl := R.horizontalChart (R.levelCircle i ((1 / 3 : ℝ) : UnitAddCircle))
  let n₀ := R.squareNormal (singularSquareFirstCoordinates b).1
  have hy : y = R.annulus hint i (n₀, ((1 / 3 : ℝ) : UnitAddCircle)) := by
    change R.annulus hint i (n₀, ((b.weights 1 : ℝ) : UnitAddCircle)) = _
    rw [hb 1]
  have hsrc : y ∈ Fl.F.source := by
    rw [hy]
    exact (regularLevel_annulus_flat_source R hint i (1 / 3) n₀).1
  let hσ := regularLevel_annulusTriangle_unique_center R hint i b hb
  let F := hga_complexLinePairIso.hom ≫
    hga_triangleExtension_pairMap (ContinuousMap.id _) Function.injective_id b hb ≫
    singularTriangleCenterPairMap σ b hσ
  have hF : relativeHomologyMap ℤ 2 F (standardComplexLocalClass ℤ 1) =
      b6m_surfaceLocalClass ℤ y :=
    (chart_annular_linear_germ_class Fl.F y hsrc (R.radius / 2) (R.period i)
      (by linarith [R.radius_pos]) (R.period_pos i) F
      (regularLevel_annulusTriangle_germ R hint i b hb)).trans
      (flatChart_localClass_surface Fl y hsrc)
  have hz := singularTriangle_relative_projection_zero
    ((R.annulusSquare hint i).comp singularSquareSecondCoordinates) ({y}ᶜ : Set T)
    (regularLevel_annulusSecondTriangle_avoids_center R hint i b hb)
  have hc₁ := singularTriangle_unique_center_cycle σ b
    (by intro j; rw [hb]; norm_num) hσ
  have he : (⟨((relativeChainProjection ℤ Q).f 2).hom
      (singularSquareChain (R.annulusSquare hint i)), hc⟩ :
      LinearMap.ker (((relativeChainFunctor ℤ).obj Q).sc 2).g.hom) =
      ⟨((relativeChainProjection ℤ Q).f 2).hom
        (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ)), hc₁⟩ := by
    apply Subtype.ext
    change ((relativeChainProjection ℤ Q).f 2).hom
      (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ) +
        Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex
          ((R.annulusSquare hint i).comp singularSquareSecondCoordinates))) = _
    rw [map_add]
    exact (congrArg (fun t ↦ ((relativeChainProjection ℤ Q).f 2).hom
      (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ)) + t) hz).trans (add_zero _)
  change (((relativeChainFunctor ℤ).obj Q).sc 2).moduleCatHomologyClass _ = _
  rw [he]
  exact (singularTriangle_unique_center_class σ b hb hσ).trans hF

end HodgeLean.Foundations.Program.G34Native
