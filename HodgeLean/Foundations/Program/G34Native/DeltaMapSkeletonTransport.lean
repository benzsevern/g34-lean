module

public import HodgeLean.Foundations.Program.G34Native.CellIndexTransport

@[expose] public section

/-! # Skeleta of characteristic maps and projection to a base decomposition -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

theorem vertex_on_edge {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (g : Fin r → G) (v : hg2_Vert g) :
    ∃ ε : hg2_Edge G r, v = hg2_src g ε ∨ v = hg2_tgt g ε := by
  rcases v with h | h | ⟨i, c⟩
  · exact ⟨Sum.inl (⟨0, hr⟩, h), Or.inl rfl⟩
  · refine ⟨Sum.inr (Sum.inl (⟨0, hr⟩, h)), Or.inr ?_⟩
    simp [hg2_tgt, hg2_Q, Fin.lt_def]
  · refine ⟨Sum.inl (i, c.out), Or.inr ?_⟩
    simp only [hg2_tgt, QuotientGroup.out_eq']

theorem delta_skeleton_edges {G X : Type} [Group G] [TopologicalSpace X] {r : ℕ}
    (hr : 0 < r) {g : Fin r → G} (F : hg8_DeltaMap g X) :
    hg8_skel1 F = ⋃ ε, Set.range (F.edge ε) := by
  apply Set.union_eq_right.mpr
  rintro _ ⟨v, rfl⟩
  obtain ⟨ε, he | he⟩ := vertex_on_edge hr g v
  · exact Set.mem_iUnion.mpr ⟨ε, 0, (F.ends ε).1.trans (congrArg F.vert he.symm)⟩
  · exact Set.mem_iUnion.mpr ⟨ε, 1, (F.ends ε).2.trans (congrArg F.vert he.symm)⟩

#print axioms vertex_on_edge
#print axioms delta_skeleton_edges
end HodgeLean.Foundations.Program.G34Native
