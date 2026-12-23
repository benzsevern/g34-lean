module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangleBoundary

@[expose] public section

/-! # Embedding and boundary clauses for the standard edge cells -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- Each standard edge is an embedded interval in the actual edge skeleton. -/
theorem peripheral_standard_edge_embedding (n : ℕ) :
    ∀ ε, Topology.IsClosedEmbedding (hg8_edge1 (peripheralStandardDelta n) ε) := by
  rintro (⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩)
  · apply (hg8_edge1 (peripheralStandardDelta n) (Sum.inl (i, x))).continuous.isClosedEmbedding
    intro t s h
    apply hg8_facePt_injective (2 : Fin 3)
    apply peripheral_standard_triangle_injective n (Sum.inl (i, x))
    exact congrArg Subtype.val h
  · apply (hg8_edge1 (peripheralStandardDelta n) (Sum.inr (Sum.inl (i, x)))).continuous.isClosedEmbedding
    intro t s h
    apply hg8_facePt_injective (1 : Fin 3)
    apply peripheral_standard_triangle_injective n (Sum.inl (i, x))
    exact congrArg Subtype.val h
  · apply (hg8_edge1 (peripheralStandardDelta n) (Sum.inr (Sum.inr (i, x)))).continuous.isClosedEmbedding
    intro t s h
    apply hg8_facePt_injective (0 : Fin 3)
    apply peripheral_standard_triangle_injective n (Sum.inl (i, x))
    exact congrArg Subtype.val h

/-- The vertex subspace is closed and contains the endpoints of every standard edge. -/
theorem peripheral_standard_edge_boundary (n : ℕ) :
    IsClosed (Subtype.val ⁻¹' hg8_skel0 (peripheralStandardDelta n) :
      Set (hg8_skel1 (peripheralStandardDelta n))) ∧
      ∀ ε t, t ∈ hg8_Iends → hg8_edge1 (peripheralStandardDelta n) ε t ∈
        (Subtype.val ⁻¹' hg8_skel0 (peripheralStandardDelta n) :
          Set (hg8_skel1 (peripheralStandardDelta n))) := by
  refine ⟨(hg8_skel_closed (peripheralStandardDelta n)).2.1.preimage continuous_subtype_val, ?_⟩
  intro ε t ht
  rcases ht with rfl | rfl
  · exact ⟨hg2_src (fun _ => (1 : Unit)) ε, ((peripheralStandardDelta n).ends ε).1.symm⟩
  · exact ⟨hg2_tgt (fun _ => (1 : Unit)) ε, ((peripheralStandardDelta n).ends ε).2.symm⟩

#print axioms peripheral_standard_edge_boundary
#print axioms peripheral_standard_edge_embedding

end HodgeLean.Foundations.Program.G34Native
