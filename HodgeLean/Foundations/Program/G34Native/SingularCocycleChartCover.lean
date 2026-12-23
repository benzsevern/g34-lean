module

public import HodgeLean.Foundations.Program.G34Native.SingularChartPrimitive
public import HodgeLean.Foundations.Program.CurveJacobianRest2Cech

@[expose] public section

/-! # A finite convex chart cover with integral cocycle primitives -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A compact charted complex curve has a finite convex chart cover on which
the specified integral one-cocycle has actual integral zero-cochain primitives.
Source: Hatcher, Algebraic Topology, §§2.1, 3.1; finite subcovers of compact spaces. -/
theorem singular_cocycle_chart_cover
    {T : Type} [TopologicalSpace T] [CompactSpace T] [ChartedSpace ℂ T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    ∃ K : b3Rest2_Cov ℂ T, ∀ x : T,
      ∃ η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of (K.O x))) 0,
        φ.comp (hg8_chainMap ⟨Subtype.val, continuous_subtype_val⟩ 1) =
          Simplicial.coboundary ℤ 0 η := by
  obtain ⟨K⟩ := b3Rest2_exists_cov (E := ℂ) (C := T)
  refine ⟨K, fun x ↦ ?_⟩
  exact singular_cocycle_chart_primitive (chartAt ℂ x)
    (Metric.ball (chartAt ℂ x x) (K.r x)) (convex_ball _ _) (K.ball_sub x)
    (chartAt ℂ x x) (K.center_mem x) φ hφ

end HodgeLean.Foundations.Program.G34Native
