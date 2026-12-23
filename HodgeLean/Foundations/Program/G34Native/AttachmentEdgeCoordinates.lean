module

public import HodgeLean.Foundations.Program.G34Native.AttachmentVertexCoordinates

@[expose] public section

/-! # Full interval coordinates for the labelled edges -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The source and target of every labelled edge belong to distinct vertex summands.
Source: G32 v0.16, Figure 1; the definitions of `hg2_src` and `hg2_tgt`. -/
theorem attachment_edge_endpoints_ne {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (ε : hg2_Edge G r) : hg2_src g ε ≠ hg2_tgt g ε := by
  rcases ε with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> simp [hg2_src, hg2_tgt]

#print axioms attachment_edge_endpoints_ne

/-- The target vertex coordinate recovers the entire parameter of its edge.
Source: Hatcher, Algebraic Topology, §2.1; affine interpolation between distinct endpoints. -/
theorem attachment_vertex_coordinate_edge {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (ε : hg2_Edge G r) (t : unitInterval) :
    attachmentVertexCoordinate g hprod (hg2_tgt g ε) ((attachmentDelta g).edge ε t) = (t : ℝ) := by
  classical
  change (1 - (t : ℝ)) * (if hg2_src g ε = hg2_tgt g ε then (1 : ℝ) else 0) +
    (t : ℝ) * (if hg2_tgt g ε = hg2_tgt g ε then (1 : ℝ) else 0) = (t : ℝ)
  simp only [if_neg (attachment_edge_endpoints_ne g ε), ite_true, mul_zero, mul_one, zero_add]

#print axioms attachment_vertex_coordinate_edge

/-- Every edge characteristic map is injective on the full interval.
Source: Hatcher, Algebraic Topology, §2.1; a continuous coordinate recovers its parameter. -/
theorem attachment_realization_edge_injective {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (ε : hg2_Edge G r) :
    Function.Injective ((attachmentDelta g).edge ε) := by
  intro s t he
  apply Subtype.ext
  have hc := congrArg (attachmentVertexCoordinate g hprod (hg2_tgt g ε)) he
  simpa only [attachment_vertex_coordinate_edge] using hc

#print axioms attachment_realization_edge_injective
end HodgeLean.Foundations.Program.G34Native
