module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryChartFrameTransport

@[expose] public section


/-! # Simultaneous local bounds for finitely many continuous entries -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- Shrinking once bounds all entries of a continuous finite matrix family.
Source: Bourbaki, General Topology, ch. I, §1, neighbourhood filters;
continuity of the norm and finite intersections of neighbourhoods. -/
theorem finite_matrix_local_bound {X : Type*} [TopologicalSpace X]
    {r s : ℕ} (U : TopologicalSpace.Opens X) (a : X) (ha : a ∈ U)
    (f : X → Matrix (Fin s) (Fin r) ℂ)
    (hf : ∀ k i, ContinuousOn (fun u ↦ f u k i) U) :
    ∃ W : TopologicalSpace.Opens X, a ∈ W ∧ W ≤ U ∧
      ∀ k i, ∀ u ∈ W, ‖f u k i‖ ≤ ‖f a k i‖ + 1 := by
  have hb : ∀ k i, ∀ᶠ u in 𝓝 a, ‖f u k i‖ < ‖f a k i‖ + 1 := by
    intro k i
    have hc := ((hf k i a ha).continuousAt (U.isOpen.mem_nhds ha)).norm
    exact hc (isOpen_Iio.mem_nhds (lt_add_one _))
  have hall : ∀ᶠ u in 𝓝 a, ∀ k i, ‖f u k i‖ < ‖f a k i‖ + 1 := by
    exact Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (hb k)
  obtain ⟨W, hWsub, hWo, haW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (U.isOpen.mem_nhds ha) hall)
  refine ⟨⟨W, hWo⟩, haW, fun u hu ↦ (hWsub hu).1, ?_⟩
  intro k i u hu
  exact ((hWsub hu).2 k i).le

#print axioms finite_matrix_local_bound
end HodgeLean.Foundations.Program
