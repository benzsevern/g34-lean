module

public import HodgeLean.Foundations.Program.G34Native.AttachmentVertexCoordinates
public import HodgeLean.Foundations.Program.G34Native.AttachmentInteriorSeparation
public import HodgeLean.Foundations.Program.G34Native.AttachmentBoundaryControl
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationCompact
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationCoverage
public import HodgeLean.Foundations.Program.PrymParabolicSkeleta

@[expose] public section

/-! # The triangle attachment contract once the quotient is Hausdorff -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Hausdorff separation is sufficient for all six triangle attachment clauses on the actual quotient.
Source: Hatcher, Algebraic Topology, §§2.1–2.2; compact injective characteristic maps and open cells. -/
theorem attachment_triangle_cells_of_t2 {G : Type} [Group G] [Finite G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1)
    [T2Space (AttachmentRealization g)] :
    hg8_Cells (hg8_skel1 (attachmentDelta g)) hg8_bd (attachmentDelta g).tri where
  closedA := (hg8_skel_closed (attachmentDelta g)).2.2
  emb τ := ((attachmentDelta g).tri τ).continuous.isClosedEmbedding
    (attachment_realization_triangle_injective g hprod τ)
  bdry τ a ha := attachment_triangle_boundary_mem (attachmentDelta g) τ a ha
  int τ a ha := attachment_triangle_interior_not_skel1 g τ a ha
  disj τ σ a b ha _hb he := (attachment_triangle_interior_unique g τ σ a b ha he).1
  cov z hz := attachment_triangles_cover_complement g z hz

#print axioms attachment_triangle_cells_of_t2
end HodgeLean.Foundations.Program.G34Native
