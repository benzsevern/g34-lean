module

public import Mathlib

/-! # Limits along connected filters in compact Hausdorff spaces
Moved unchanged from `HurwitzFamilyMarkedB62cExtension.lean` so that Foundations files outside the
Papers closure can use them. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

open Filter Topology Set
open scoped Topology

theorem b6m_connected_filter_finite_cluster {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (F : Filter Y) [F.NeBot]
    (hconn : ∀ V ∈ F, ∃ S ∈ F, IsPreconnected S ∧ S ⊆ V)
    (hfin : {y | ClusterPt y F}.Finite) : ∃ y, F ≤ 𝓝 y := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace F
  refine ⟨y, le_nhds_of_unique_clusterPt ?_⟩
  intro z hz
  by_contra hzy
  obtain ⟨V, W, hV, hW, hyV, hrestW, hVW⟩ :=
    normal_separation (isClosed_singleton : IsClosed ({y} : Set Y))
      hfin.sdiff.isClosed
      (by simp : Disjoint ({y} : Set Y) ({q | ClusterPt q F} \ {y}))
  have hcover : {q | ClusterPt q F} ⊆ V ∪ W := by
    intro q hq
    by_cases hqy : q = y
    · exact Or.inl (hyV (by simpa [hqy]))
    · exact Or.inr (hrestW ⟨hq, hqy⟩)
  have hmem : V ∪ W ∈ F :=
    (isCompact_univ.le_nhdsSet_of_clusterPt (s' := {q | ClusterPt q F})
      univ_mem (fun _ _ h ↦ h)) ((hV.union hW).mem_nhdsSet.mpr hcover)
  obtain ⟨S, hS, hSc, hSVW⟩ := hconn _ hmem
  obtain ⟨v, hvV, hvS⟩ := clusterPt_iff_nonempty.mp hy
    (hV.mem_nhds (hyV (mem_singleton y))) hS
  obtain ⟨w, hwW, hwS⟩ := clusterPt_iff_nonempty.mp hz
    (hW.mem_nhds (hrestW ⟨hz, hzy⟩)) hS
  exact Set.disjoint_left.mp hVW
    (hSc.subset_left_of_subset_union hV hW hVW hSVW ⟨v, hvS, hvV⟩ hwS) hwW

theorem b6m_connected_filter_finite_fibre {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CompactSpace Y] [T2Space Y]
    (F : Filter Y) [F.NeBot]
    (hconn : ∀ V ∈ F, ∃ S ∈ F, IsPreconnected S ∧ S ⊆ V)
    (k : Y → X) (hk : Continuous k) (x : X) (hfin : (k ⁻¹' {x}).Finite)
    (ht : Tendsto k F (𝓝 x)) : ∃ y, k y = x ∧ F ≤ 𝓝 y := by
  have hcluster : ∀ y, ClusterPt y F → k y = x := by
    intro y hy
    exact eq_of_nhds_neBot (hy.map hk.continuousAt ht)
  have hfinite : {y | ClusterPt y F}.Finite := hfin.subset (fun y hy ↦ hcluster y hy)
  obtain ⟨y, hy⟩ := b6m_connected_filter_finite_cluster F hconn hfinite
  exact ⟨y, hcluster y (ClusterPt.of_le_nhds hy), hy⟩

end HodgeLean.Foundations.Program
