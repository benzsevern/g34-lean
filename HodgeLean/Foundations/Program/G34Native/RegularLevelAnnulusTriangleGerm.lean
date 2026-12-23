module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusTriangleFibre
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusFlatSource
public import HodgeLean.Foundations.Program.G34Native.SingularTriangleUniqueCenterClass
public import HodgeLean.Foundations.Program.G34Native.AnnularTriangleLinearOrientation
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionWedge

@[expose] public section

/-! # The exact local germ of the first retained annular triangle -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The unique-center local map of the actual first annular triangle has the
retained flat inverse-chart germ with its positive normal and vertical scales.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates;
Hatcher, Algebraic Topology, §3.3, the local triangle map. -/
theorem regularLevel_annulusTriangle_germ
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (b : StdSimplex ℝ (Fin 3)) (hb : ∀ j, b.weights j = 1 / 3) :
    let σ := (R.annulusSquare hint i).comp singularSquareFirstCoordinates
    let Fl := R.horizontalChart (R.levelCircle i ((1 / 3 : ℝ) : UnitAddCircle))
    let F := hga_complexLinePairIso.hom ≫
      hga_triangleExtension_pairMap (ContinuousMap.id _) Function.injective_id b hb ≫
      singularTriangleCenterPairMap σ b (regularLevel_annulusTriangle_unique_center R hint i b hb)
    ∀ᶠ z : Fin 1 → ℂ in 𝓝 0,
      TopPair.Hom.fst F z = Fl.F.symm (Fl.F (σ b) +
        annularTriangleLinearDeformation (R.radius / 2) (R.period i) 1 (z 0)) := by
  intro σ Fl F
  let n₀ := R.squareNormal (singularSquareFirstCoordinates b).1
  have hy : σ b = R.annulus hint i (n₀, ((1 / 3 : ℝ) : UnitAddCircle)) := by
    change R.annulus hint i (n₀, ((b.weights 1 : ℝ) : UnitAddCircle)) = _
    rw [hb 1]
  have htest : Fl.F (σ b) = Fl.F (R.curve i (R.period i * (1 / 3))) + ((n₀ : ℝ) : ℂ) := by
    rw [hy]
    exact (regularLevel_annulus_flat_source R hint i (1 / 3) n₀).2
  have hw : ∀ᶠ z : Fin 1 → ℂ in 𝓝 0, ∀ j,
      (hga_triangleRetraction (z 0)).weights j =
        (![(1 : ℝ) / 3 - (z 0).re - (z 0).im,
          1 / 3 + (z 0).re, 1 / 3 + (z 0).im] : Fin 3 → ℝ) j :=
    ((continuous_apply (0 : Fin 1)).tendsto (0 : Fin 1 → ℂ)).eventually
      hga_triangleRetraction_eventually_weights
  have ht : Tendsto (fun z : Fin 1 → ℂ ↦ (1 / 3 : ℝ) + (z 0).re)
      (𝓝 0) (𝓝 (1 / 3)) := by
    have hc : Continuous (fun z : Fin 1 → ℂ ↦ (1 / 3 : ℝ) + (z 0).re) := by fun_prop
    simpa only [Pi.zero_apply, Complex.zero_re, add_zero] using hc.tendsto (0 : Fin 1 → ℂ)
  filter_upwards [hw, ht.eventually (regularLevel_annulus_flat_formula R hint i (1 / 3))]
    with z hz hf
  have hz1 : (hga_triangleRetraction (z 0)).weights 1 = 1 / 3 + (z 0).re := by
    simpa using hz 1
  have hz2 : (hga_triangleRetraction (z 0)).weights 2 = 1 / 3 + (z 0).im := by
    simpa using hz 2
  change R.annulus hint i
    (R.squareNormal (singularSquareFirstCoordinates (hga_triangleRetraction (z 0))).1,
      (((hga_triangleRetraction (z 0)).weights 1 : ℝ) : UnitAddCircle)) = _
  rw [hz1]
  rw [hf, htest]
  congr 1
  change Fl.F (R.curve i (R.period i * (1 / 3))) +
      (((-(R.radius / 4) + (R.radius / 2) *
        ((hga_triangleRetraction (z 0)).weights 1 +
          (hga_triangleRetraction (z 0)).weights 2) : ℝ) : ℂ)) -
        Complex.I * (R.period i : ℂ) * (((1 / 3 + (z 0).re) - 1 / 3 : ℝ) : ℂ) = _
  rw [hz1, hz2]
  change _ = (Fl.F (R.curve i (R.period i * (1 / 3))) +
    (((-(R.radius / 4) + (R.radius / 2) * (b.weights 1 + b.weights 2) : ℝ) : ℂ))) + _
  rw [hb 1, hb 2]
  apply Complex.ext <;> simp [annularTriangleLinearDeformation] <;> ring

end HodgeLean.Foundations.Program.G34Native
