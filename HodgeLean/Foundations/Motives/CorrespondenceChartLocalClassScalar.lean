module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCoclassPullback

@[expose] public section

/-! # Exact scalar coordinates of chart-local homology classes -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Any functional normalized on the original chart class reads the exact
scalar of every class in the original local homology line. -/
theorem chart_local_class_eq_evaluation_smul
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d k : ℕ) (hk : 2 * d = k) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source)
    (α : RelativeHomology ℚ (pointComplementPair x) k →ₗ[ℚ] ℚ)
    (hα : α (hk ▸ localClassOfChart d e x hx) = 1)
    (v : RelativeHomology ℚ (pointComplementPair x) k) :
    v = α v • (hk ▸ localClassOfChart d e x hx) := by
  subst k
  have hmem : v ∈ Submodule.span ℚ {localClassOfChart d e x hx} := by
    rw [span_localClassOfChart_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  rw [← hc, map_smul, hα]
  simp only [smul_eq_mul, mul_one]

end HodgeLean.Foundations.Motives
