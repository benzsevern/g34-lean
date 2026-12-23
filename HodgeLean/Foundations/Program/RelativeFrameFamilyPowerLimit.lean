module

public import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
public import HodgeLean.Foundations.Program.ConnectedFilterLimit

/-! # The limit at the centre of a punctured power parametrisation
Moved unchanged from `RelativeFrameFamilyGeometry.lean` so that Foundations files outside the
Papers closure can use it. -/

@[expose] public section

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff
namespace HodgeLean.Foundations.Program

theorem rf7_punctured_power_limit {C : Type} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    (f : C → OnePoint ℂ) (hf : Continuous f) (c : ℂ)
    (hfin : (f ⁻¹' {(c : OnePoint ℂ)}).Finite)
    (R : ℝ) (hR : 0 < R) (k : ℕ) (hk : 0 < k) (j : ℂ → C)
    (hj : ContinuousOn j (Metric.ball (0 : ℂ) R \ {0}))
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, f (j z) = ((c + z ^ k : ℂ) : OnePoint ℂ)) :
    ∃ x, f x = (c : OnePoint ℂ) ∧ Tendsto j (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
  refine b6m_connected_filter_finite_fibre (map j (𝓝[≠] (0 : ℂ))) ?_ f hf
    (c : OnePoint ℂ) hfin ?_
  · intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.mp hV
    let δ := min ε R
    have hδ : 0 < δ := lt_min hε hR
    have hδR : δ ≤ R := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    let S := Metric.ball (0 : ℂ) δ \ {0}
    have hS : S ∈ 𝓝[≠] (0 : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    have hSR : S ⊆ Metric.ball (0 : ℂ) R \ {0} :=
      Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hδR)
    have hSc : IsPreconnected S := by
      have hh : PathConnectedSpace S :=
        rf7_puncturedDisc_pathConnected 0 0 δ (by simpa using hδ)
      exact (isPathConnected_iff_pathConnectedSpace.mpr hh).isConnected.isPreconnected
    refine ⟨j '' S, image_mem_map hS, hSc.image j (hj.mono hSR), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hεV ⟨Metric.ball_subset_ball hδε hz.1, hz.2⟩
  · rw [tendsto_map'_iff]
    have heq : (f ∘ j) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ ↦ ((c + z ^ k : ℂ) : OnePoint ℂ)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR),
        self_mem_nhdsWithin] with z hz hzne
      exact hp z ⟨hz, hzne⟩
    have hc : Continuous (fun z : ℂ ↦ ((c + z ^ k : ℂ) : OnePoint ℂ)) :=
      OnePoint.continuous_coe.comp (continuous_const.add (continuous_pow k))
    have ht := hc.continuousAt.tendsto.mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
    have ht' : Tendsto (fun z : ℂ ↦ ((c + z ^ k : ℂ) : OnePoint ℂ))
        (𝓝[≠] (0 : ℂ)) (𝓝 (c : OnePoint ℂ)) := by
      simpa only [zero_pow hk.ne', add_zero] using ht
    exact ht'.congr' heq.symm

end HodgeLean.Foundations.Program
