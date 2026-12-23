module

public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeBubble

@[expose] public section

/-! # Distinct edge interiors and the vertex skeleton -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An interior edge point cannot meet any quotient vertex.
Source: Hatcher, Algebraic Topology, §2.1; continuous functions separating the open strata. -/
theorem attachment_edge_interior_not_skel0 {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (ε : hg2_Edge G r) (t : unitInterval) (ht : t ∉ hg8_Iends) :
    (attachmentDelta g).edge ε t ∉ hg8_skel0 (attachmentDelta g) := by
  rintro ⟨v, hv⟩
  have hp := attachment_edge_bubble_pos g ε t ht
  rw [← hv, (attachment_edge_bubble_values g ε).1 v] at hp
  norm_num at hp

#print axioms attachment_edge_interior_not_skel0

/-- An interior edge point cannot have a representative with another edge label.
Source: Hatcher, Algebraic Topology, §2.1; continuous functions distinguishing open edges. -/
theorem attachment_edge_interior_label_unique {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (ε δ : hg2_Edge G r) (s t : unitInterval) (hs : s ∉ hg8_Iends)
    (h : (attachmentDelta g).edge ε s = (attachmentDelta g).edge δ t) : ε = δ := by
  by_contra hn
  have hp := attachment_edge_bubble_pos g ε s hs
  rw [h, (attachment_edge_bubble_values g ε).2.2 δ (Ne.symm hn) t] at hp
  norm_num at hp

#print axioms attachment_edge_interior_label_unique
end HodgeLean.Foundations.Program.G34Native
