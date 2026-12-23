module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationMap

@[expose] public section

/-! # Coverage of the labelled realization by its characteristic maps -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every point outside the edge skeleton is represented by a labelled triangle.
Source: Hatcher, Algebraic Topology, §2.1; the disjoint-cell quotient construction. -/
theorem attachment_triangles_cover_complement {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (z : AttachmentRealization g)
    (hz : z ∉ hg8_skel1 (attachmentDelta g)) :
    ∃ τ a, (attachmentDelta g).tri τ a = z := by
  revert hz
  refine Quotient.inductionOn z ?_
  intro p
  rcases p with ⟨v, u⟩ | ⟨ε, t⟩ | ⟨τ, a⟩
  · cases u
    intro hz
    exact False.elim (hz (Or.inl ⟨v, rfl⟩))
  · intro hz
    exact False.elim (hz (Or.inr (Set.mem_iUnion.mpr ⟨ε, t, rfl⟩)))
  · intro _
    exact ⟨τ, a, rfl⟩

#print axioms attachment_triangles_cover_complement
end HodgeLean.Foundations.Program.G34Native
