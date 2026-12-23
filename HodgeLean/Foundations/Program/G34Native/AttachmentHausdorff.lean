module

public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeCoordinates
public import HodgeLean.Foundations.Program.G34Native.AttachmentEdgeBubble
public import HodgeLean.Foundations.Program.G34Native.AttachmentTriangleBubble
public import HodgeLean.Foundations.Program.G34Native.AttachmentStrata

@[expose] public section

/-! # Continuous coordinates separate all points of the labelled realization -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Vertex, edge and triangle coordinates together distinguish every pair of quotient points.
Source: Hatcher, Algebraic Topology, §2.1; the three open strata and barycentric coordinates. -/
theorem attachment_coordinates_separate {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (x y : AttachmentRealization g)
    (hv : ∀ v, attachmentVertexCoordinate g hprod v x = attachmentVertexCoordinate g hprod v y)
    (he : ∀ ε, attachmentEdgeBubble g ε x = attachmentEdgeBubble g ε y)
    (ht : ∀ τ, attachmentTriangleBubble g τ x = attachmentTriangleBubble g τ y) : x = y := by
  classical
  rcases attachment_strata_cover g x with ⟨v, rfl⟩ | ⟨ε, s, hs, rfl⟩ | ⟨τ, a, ha, rfl⟩
  · rcases attachment_strata_cover g y with ⟨u, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
    · by_cases h : v = u
      · subst u; rfl
      · have hc := hv v
        rw [(attachment_vertex_coordinate_vertex g hprod v).1,
          (attachment_vertex_coordinate_vertex g hprod v).2 u (Ne.symm h)] at hc
        norm_num at hc
    · have hp := attachment_edge_bubble_pos g δ t ht'
      rw [← he δ, (attachment_edge_bubble_values g δ).1 v] at hp
      norm_num at hp
    · have hp := attachment_triangle_bubble_pos g σ b hb
      rw [← ht σ, (attachment_triangle_bubble_values g σ).1 _ (Or.inl ⟨v, rfl⟩)] at hp
      norm_num at hp
  · rcases attachment_strata_cover g y with ⟨u, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
    · have hp := attachment_edge_bubble_pos g ε s hs
      rw [he ε, (attachment_edge_bubble_values g ε).1 u] at hp
      norm_num at hp
    · by_cases h : ε = δ
      · subst δ
        apply congrArg ((attachmentDelta g).edge ε)
        apply Subtype.ext
        simpa only [attachment_vertex_coordinate_edge] using hv (hg2_tgt g ε)
      · have hp := attachment_edge_bubble_pos g ε s hs
        rw [he ε, (attachment_edge_bubble_values g ε).2.2 δ (Ne.symm h) t] at hp
        norm_num at hp
    · have hp := attachment_triangle_bubble_pos g σ b hb
      rw [← ht σ, (attachment_triangle_bubble_values g σ).1 _
        (Or.inr (Set.mem_iUnion.mpr ⟨ε, s, rfl⟩))] at hp
      norm_num at hp
  · rcases attachment_strata_cover g y with ⟨u, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
    · have hp := attachment_triangle_bubble_pos g τ a ha
      rw [ht τ, (attachment_triangle_bubble_values g τ).1 _ (Or.inl ⟨u, rfl⟩)] at hp
      norm_num at hp
    · have hp := attachment_triangle_bubble_pos g τ a ha
      rw [ht τ, (attachment_triangle_bubble_values g τ).1 _
        (Or.inr (Set.mem_iUnion.mpr ⟨δ, t, rfl⟩))] at hp
      norm_num at hp
    · by_cases h : τ = σ
      · subst σ
        apply congrArg ((attachmentDelta g).tri τ)
        apply StdSimplex.ext
        apply Finsupp.ext
        intro i
        simpa only [attachment_vertex_coordinate_triangle] using hv (attachmentTriangleVertices g τ i)
      · have hp := attachment_triangle_bubble_pos g τ a ha
        rw [ht τ, (attachment_triangle_bubble_values g τ).2.2 σ (Ne.symm h) b] at hp
        norm_num at hp

#print axioms attachment_coordinates_separate

/-- The product of all continuous cell coordinates makes the labelled realization Hausdorff.
Source: Hatcher, Algebraic Topology, §2.1; separation of finite realizations;
Mathlib `T2Space.of_injective_continuous`. -/
theorem attachment_realization_t2 {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) : T2Space (AttachmentRealization g) := by
  let f : AttachmentRealization g → (hg2_Vert g ⊕ hg2_Edge G r ⊕ hg2_Tri G r) → ℝ :=
    fun x => Sum.elim (fun v => attachmentVertexCoordinate g hprod v x)
      (Sum.elim (fun ε => attachmentEdgeBubble g ε x) (fun τ => attachmentTriangleBubble g τ x))
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    rcases i with v | ε | τ
    · exact (attachmentVertexCoordinate g hprod v).continuous
    · exact (attachmentEdgeBubble g ε).continuous
    · exact (attachmentTriangleBubble g τ).continuous
  have hi : Function.Injective f := by
    intro x y h
    exact attachment_coordinates_separate g hprod x y
      (fun v => congrFun h (Sum.inl v))
      (fun ε => congrFun h (Sum.inr (Sum.inl ε)))
      (fun τ => congrFun h (Sum.inr (Sum.inr τ)))
  exact T2Space.of_injective_continuous hi hc

#print axioms attachment_realization_t2
end HodgeLean.Foundations.Program.G34Native
