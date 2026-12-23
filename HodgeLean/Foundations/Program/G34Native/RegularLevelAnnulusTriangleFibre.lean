module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSquare
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionTriangleModel

@[expose] public section

/-! # The unique barycentric test fibre of an actual annular triangle -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The first annular triangle has a unique preimage of its barycentre,
although its two right-hand vertices represent the same circle point.
Source: the retained annular embedding and the ordered square coordinates. -/
theorem regularLevel_annulusTriangle_unique_center (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (b : StdSimplex ℝ (Fin 3)) (hb : ∀ j, b.weights j = 1 / 3)
    (a : StdSimplex ℝ (Fin 3))
    (he : (R.annulusSquare hint i).comp singularSquareFirstCoordinates a =
      (R.annulusSquare hint i).comp singularSquareFirstCoordinates b) : a = b := by
  have h := regularLevel_annulus_injective R hint i he
  have hn := congrArg
    (fun p : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle ↦ (p.1 : ℝ)) h
  change -(R.radius / 4) + (R.radius / 2) * (a.weights 1 + a.weights 2) =
    -(R.radius / 4) + (R.radius / 2) * (b.weights 1 + b.weights 2) at hn
  rw [hb 1, hb 2] at hn
  have hs : a.weights 1 + a.weights 2 = 2 / 3 := by nlinarith [R.radius_pos]
  have hz := congrArg Prod.snd h
  change ((a.weights 1 : ℝ) : UnitAddCircle) = ((b.weights 1 : ℝ) : UnitAddCircle) at hz
  rw [hb 1] at hz
  have h1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show a.weights 1 ∈ Ico (0 : ℝ) (0 + 1) from
      ⟨a.weights_nonneg 1, by linarith [a.weights_nonneg 2]⟩)
    (show (1 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by constructor <;> norm_num)).mp hz
  apply StdSimplex.ext
  ext j
  fin_cases j
  · exact (show a.weights 0 = 1 / 3 by linarith [hg5_sum3 a]).trans (hb 0).symm
  · exact h1.trans (hb 1).symm
  · exact (show a.weights 2 = 1 / 3 by linarith).trans (hb 2).symm

/-- The second annular triangle misses the first triangle's barycentric test
point, including along the periodic seam.
Source: the retained annular embedding and the ordered square coordinates. -/
theorem regularLevel_annulusSecondTriangle_avoids_center (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (b : StdSimplex ℝ (Fin 3)) (hb : ∀ j, b.weights j = 1 / 3)
    (a : StdSimplex ℝ (Fin 3)) :
    (R.annulusSquare hint i).comp singularSquareSecondCoordinates a ≠
      (R.annulusSquare hint i).comp singularSquareFirstCoordinates b := by
  intro he
  have h := regularLevel_annulus_injective R hint i he
  have hn := congrArg
    (fun p : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) × UnitAddCircle ↦ (p.1 : ℝ)) h
  change -(R.radius / 4) + (R.radius / 2) * a.weights 2 =
    -(R.radius / 4) + (R.radius / 2) * (b.weights 1 + b.weights 2) at hn
  rw [hb 1, hb 2] at hn
  have hs : a.weights 2 = 2 / 3 := by nlinarith [R.radius_pos]
  have hz := congrArg Prod.snd h
  change ((a.weights 1 + a.weights 2 : ℝ) : UnitAddCircle) =
    ((b.weights 1 : ℝ) : UnitAddCircle) at hz
  rw [hb 1] at hz
  have h1 := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (show a.weights 1 + a.weights 2 ∈ Ioc (0 : ℝ) (0 + 1) from
      ⟨by linarith [a.weights_nonneg 1], by linarith [hg5_sum3 a, a.weights_nonneg 0]⟩)
    (show (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (0 + 1) by constructor <;> norm_num)).mp hz
  linarith [a.weights_nonneg 1]

end HodgeLean.Foundations.Program.G34Native
