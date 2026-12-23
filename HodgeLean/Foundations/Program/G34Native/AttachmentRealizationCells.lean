module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealization
public import HodgeLean.Foundations.Program.G34Native.AttachmentHausdorff
public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeCells
public import HodgeLean.Foundations.Program.G34Native.AttachmentTriangleCells

@[expose] public section

/-! # Cell contracts for the labelled finite realization -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The labelled quotient has its regular vertex, edge and triangle attachments.
Source: Hatcher, Algebraic Topology, §§2.1–2.2, realization and characteristic maps of a delta complex.
The supplied group tuple supplies the cyclic incidence at the last face. -/
theorem attachment_realization_cells_aux {G : Type} [Group G] [Finite G]
    {r : ℕ} (g : Fin r → G) (hr : 2 ≤ r) (hg : b4_Nielsen g)
    (hne : ∀ i, g i ≠ 1) :
    let F := attachmentDelta g
    Function.Injective F.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F) ∧
      hg8_Cells (hg8_skel1 F) hg8_bd F.tri := by
  letI : T2Space (AttachmentRealization g) := attachment_realization_t2 g hg.1
  exact ⟨attachment_realization_vertices_injective g hg.1,
    attachment_edge_cells_of_t2 g hg.1, attachment_triangle_cells_of_t2 g hg.1⟩

#print axioms attachment_realization_cells_aux
end HodgeLean.Foundations.Program.G34Native
