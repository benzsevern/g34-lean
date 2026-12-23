module

public import HodgeLean.Foundations.Program.G34Native.AttachmentBoundaryControl
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationCoverage

@[expose] public section

/-! # Every quotient point lies in a labelled open stratum -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every quotient point is a vertex, an interior edge point or an interior triangle point.
Source: Hatcher, Algebraic Topology, §2.1, open cells of the realization. -/
theorem attachment_strata_cover {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (z : AttachmentRealization g) :
    (∃ v, (attachmentDelta g).vert v = z) ∨
      (∃ ε t, t ∉ hg8_Iends ∧ (attachmentDelta g).edge ε t = z) ∨
      (∃ τ a, a ∉ hg8_bd ∧ (attachmentDelta g).tri τ a = z) := by
  classical
  by_cases hz : z ∈ hg8_skel1 (attachmentDelta g)
  · rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨ε, t, ht⟩ := Set.mem_iUnion.mp hz
      by_cases he : t ∈ hg8_Iends
      · rcases he with rfl | rfl
        · exact Or.inl ⟨hg2_src g ε, ((attachmentDelta g).ends ε).1.symm.trans ht⟩
        · exact Or.inl ⟨hg2_tgt g ε, ((attachmentDelta g).ends ε).2.symm.trans ht⟩
      · exact Or.inr (Or.inl ⟨ε, t, he, ht⟩)
  · obtain ⟨τ, a, he⟩ := attachment_triangles_cover_complement g z hz
    refine Or.inr (Or.inr ⟨τ, a, ?_, he⟩)
    intro ha
    exact hz (he ▸ attachment_triangle_boundary_mem (attachmentDelta g) τ a ha)

#print axioms attachment_strata_cover
end HodgeLean.Foundations.Program.G34Native
