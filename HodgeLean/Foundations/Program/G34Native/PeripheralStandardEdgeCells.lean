module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeSeparation
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeRegularity
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeBoundary

@[expose] public section

/-! # The edge attachment contract for the arbitrary-rank standard sphere -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The explicit standard edges satisfy the full attachment contract over their vertex skeleton. -/
theorem peripheral_standard_edge_cells (n : ℕ) :
    hg8_Cells (Subtype.val ⁻¹' hg8_skel0 (peripheralStandardDelta n) :
      Set (hg8_skel1 (peripheralStandardDelta n))) hg8_Iends
      (hg8_edge1 (peripheralStandardDelta n)) := by
  have hint : ∀ s : unitInterval, s ∉ hg8_Iends → s ∈ Set.Ioo 0 1 := by
    intro s hs
    rcases hg8_unit_endpoint' s with h | h | h
    · exact (hs (Or.inl h)).elim
    · exact (hs (Or.inr h)).elim
    · exact h
  obtain ⟨hclosed, hbd⟩ := peripheral_standard_edge_boundary n
  refine ⟨hclosed, peripheral_standard_edge_embedding n, hbd, ?_, ?_, ?_⟩
  · intro ε s hs
    rintro ⟨v, hv⟩
    exact peripheral_standard_open_edge_vertex_ne n ε s (hint s hs) v hv.symm
  · intro ε δ s t hs ht heq
    exact peripheral_standard_edge_label_unique n ε δ s t (hint s hs) (hint t ht)
      (congrArg Subtype.val heq)
  · intro z hz
    rcases z.property with h | h
    · exact (hz h).elim
    · obtain ⟨ε, t, ht⟩ := Set.mem_iUnion.mp h
      exact ⟨ε, t, Subtype.ext ht⟩

#print axioms peripheral_standard_edge_cells
end HodgeLean.Foundations.Program.G34Native
