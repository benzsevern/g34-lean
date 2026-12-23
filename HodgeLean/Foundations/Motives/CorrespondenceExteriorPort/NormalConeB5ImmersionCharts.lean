module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SmoothCharts

import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteNormalization

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open Filter Topology

theorem a3b5_closedImmersion_chart_analyticAt
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y) :
    AnalyticAt ℂ
      ((localChart X d (Point.map i z)).symm.trans
        (closedImmersionHolomorphicFlatteningChart X Y i m d z))
      (localChart X d (Point.map i z) (Point.map i z)) := by
  apply (analyticAt_closedImmersionNormalCoordinateChange X Y i m d z).congr
  let L := localChart X d (Point.map i z)
  have ht : L.target ∈ 𝓝 (L (Point.map i z)) :=
    L.open_target.mem_nhds (L.map_source (mem_localChart_source X d (Point.map i z)))
  filter_upwards [ht] with v hv
  change closedImmersionNormalCoordinateChange X Y i m d z v =
    closedImmersionNormalCoordinateChange X Y i m d z (L (L.symm v))
  rw [L.right_inv hv]

theorem a3b5_closedImmersion_holChart
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin (d - m) → ℂ)),
      Point.map i z ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ Set.range (Point.map i) ↔ (e y).2 = 0) ∧
      a3b4_IsHolChart X.hom e := by
  let e := closedImmersionHolomorphicFlatteningChart X Y i m d z
  have hz : Point.map i z ∈ e.source :=
    closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z
  obtain ⟨U, hU, hzU, hhol⟩ := a3b5_holChart_of_analyticAt_nonprojective X d e
    (Point.map i z) hz (a3b5_closedImmersion_chart_analyticAt X Y i m d z)
  refine ⟨e.restrOpen U hU, ⟨hz, hzU⟩, ?_, hhol⟩
  intro y hy
  exact closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z y hy.1

theorem a3b5_lifted_closedImmersion_holChart
    (X Y O : Over (Spec ↧ℂ)) (i : Y ⟶ X) (j : X ⟶ O) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension d O.hom] [IsClosedImmersion i.left] [Etale j.left]
    [LocallyOfFiniteType O.hom] [QuasiCompact O.hom] [IsSeparated O.hom]
    (hj : IsOpenEmbedding (Point.map j)) (S : Set (ComplexPoint O))
    (hS : Point.map j ⁻¹' S = Set.range (Point.map i)) (z : ComplexPoint Y) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint O) ((Fin m → ℂ) × (Fin (d - m) → ℂ)),
      Point.map j (Point.map i z) ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) ∧ a3b4_IsHolChart O.hom e := by
  let e₀ := closedImmersionHolomorphicFlatteningChart X Y i m d z
  let e := e₀.lift_openEmbedding hj
  have hz : Point.map j (Point.map i z) ∈ e.source :=
    ⟨Point.map i z, closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z, rfl⟩
  have he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    change Point.map j y ∈ S ↔ (e₀.lift_openEmbedding hj (Point.map j y)).2 = 0
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    change y ∈ Point.map j ⁻¹' S ↔ _
    rw [hS]
    exact closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z y hy
  have hA := (AlgebraicGeometry.SingularCycles.absolute_lifted_flatteningChart_analytic
    X Y O i j m d hj z).1
  obtain ⟨U, hU, hzU, hhol⟩ := a3b5_holChart_of_analyticAt_nonprojective O d e
    (Point.map j (Point.map i z)) hz hA
  exact ⟨e.restrOpen U hU, ⟨hz, hzU⟩, fun y hy => he y hy.1, hhol⟩

#print axioms a3b5_lifted_closedImmersion_holChart
#print axioms a3b5_closedImmersion_holChart
#print axioms a3b5_closedImmersion_chart_analyticAt
end HodgeLean.Adapters
