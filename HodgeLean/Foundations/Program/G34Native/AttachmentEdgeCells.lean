module

public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeInteriors
public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeCoordinates
public import HodgeLean.Foundations.Program.PrymParabolicSkeleta

@[expose] public section

/-! # The edge attachment contract once the quotient is Hausdorff -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- All six edge attachment clauses hold for the actual edge skeleton of the Hausdorff quotient.
Source: Hatcher, Algebraic Topology, §§2.1–2.2; compact interval characteristic maps and open cells. -/
theorem attachment_edge_cells_of_t2 {G : Type} [Group G] [Finite G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1)
    [T2Space (AttachmentRealization g)] :
    hg8_Cells (Subtype.val ⁻¹' hg8_skel0 (attachmentDelta g) : Set (hg8_skel1 (attachmentDelta g)))
      hg8_Iends (hg8_edge1 (attachmentDelta g)) where
  closedA := (hg8_skel_closed (attachmentDelta g)).2.1.preimage continuous_subtype_val
  emb ε := (hg8_edge1 (attachmentDelta g) ε).continuous.isClosedEmbedding (by
    intro s t h
    exact attachment_realization_edge_injective g hprod ε (congrArg Subtype.val h))
  bdry ε t ht := by
    rcases ht with rfl | rfl
    · exact ⟨hg2_src g ε, ((attachmentDelta g).ends ε).1.symm⟩
    · exact ⟨hg2_tgt g ε, ((attachmentDelta g).ends ε).2.symm⟩
  int ε t ht := attachment_edge_interior_not_skel0 g ε t ht
  disj ε δ s t hs _ht h :=
    attachment_edge_interior_label_unique g ε δ s t hs (congrArg Subtype.val h)
  cov z hz := by
    rcases z.property with h | h
    · exact False.elim (hz h)
    · obtain ⟨ε, t, ht⟩ := Set.mem_iUnion.mp h
      exact ⟨ε, t, Subtype.ext ht⟩

#print axioms attachment_edge_cells_of_t2
end HodgeLean.Foundations.Program.G34Native
