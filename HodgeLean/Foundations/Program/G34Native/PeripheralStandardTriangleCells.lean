module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorDisjoint
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCoverage
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangleBoundary

@[expose] public section

/-! # The triangle attachment contract for the arbitrary-rank standard sphere -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Standard triangle interiors avoid every characteristic edge. -/
theorem peripheral_standard_interior_edge_ne (n : ℕ) (τ : hg2_Tri Unit (n + 2))
    (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j)
    (ε : hg2_Edge Unit (n + 2)) (t : unitInterval) :
    (peripheralStandardDelta n).tri τ a ≠ (peripheralStandardDelta n).edge ε t := by
  rcases ε with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (i, ())) a
      (hg8_facePt 2 t) ha ⟨2, hg8_facePt_weight_self 2 t⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (i, ())) a
      (hg8_facePt 1 t) ha ⟨1, hg8_facePt_weight_self 1 t⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (i, ())) a
      (hg8_facePt 0 t) ha ⟨0, hg8_facePt_weight_self 0 t⟩

/-- Standard triangle interiors avoid every vertex, including the puncture vertices. -/
theorem peripheral_standard_interior_vertex_ne (n : ℕ) (τ : hg2_Tri Unit (n + 2))
    (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j)
    (v : hg2_Vert (fun _ : Fin (n + 2) => (1 : Unit))) :
    (peripheralStandardDelta n).tri τ a ≠ (peripheralStandardDelta n).vert v := by
  rcases v with ⟨⟩ | ⟨⟩ | ⟨i, c⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (⟨0, by omega⟩, ()))
      a (StdSimplex.single 0) ha ⟨1, by simp⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (⟨0, by omega⟩, ()))
      a (StdSimplex.single 2) ha ⟨1, by simp⟩
  · exact peripheral_standard_interior_boundary_ne n τ (Sum.inl (i, c.out))
      a (StdSimplex.single 1) ha ⟨0, by simp⟩

/-- The explicit standard triangles satisfy the full attachment contract over their skeleton. -/
theorem peripheral_standard_triangle_cells (n : ℕ) :
    hg8_Cells (hg8_skel1 (peripheralStandardDelta n)) hg8_bd
      (peripheralStandardDelta n).tri := by
  obtain ⟨hclosed, hemb, hbd⟩ := peripheral_standard_triangle_boundary n
  refine ⟨hclosed, hemb, hbd, ?_, ?_, ?_⟩
  · intro τ a ha
    have hpos : ∀ j, 0 < a.weights j := by
      intro j
      exact lt_of_le_of_ne (a.weights_nonneg j) (Ne.symm (fun hj => ha ⟨j, hj⟩))
    rintro (⟨v, hv⟩ | hedge)
    · exact peripheral_standard_interior_vertex_ne n τ a hpos v hv.symm
    · obtain ⟨ε, t, ht⟩ := Set.mem_iUnion.mp hedge
      exact peripheral_standard_interior_edge_ne n τ a hpos ε t ht.symm
  · intro τ σ a c ha hc heq
    apply peripheral_standard_interior_unique n τ σ a c
    · intro j
      exact lt_of_le_of_ne (a.weights_nonneg j) (Ne.symm (fun hj => ha ⟨j, hj⟩))
    · intro j
      exact lt_of_le_of_ne (c.weights_nonneg j) (Ne.symm (fun hj => hc ⟨j, hj⟩))
    · exact heq
  · intro z _
    exact peripheral_standard_triangle_cover n z

#print axioms peripheral_standard_interior_edge_ne
#print axioms peripheral_standard_interior_vertex_ne
#print axioms peripheral_standard_triangle_cells
end HodgeLean.Foundations.Program.G34Native
