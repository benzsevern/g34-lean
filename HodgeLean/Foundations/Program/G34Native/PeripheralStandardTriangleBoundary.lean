module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardVertices
public import HodgeLean.Foundations.Program.G34Native.AttachmentBoundaryControl
public import HodgeLean.Foundations.Program.PrymParabolicSkeleta

@[expose] public section

/-! # Boundary and embedding clauses for the standard triangle cells -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The standard triangle skeleton is closed, every triangle is embedded, and its boundary
lies in the skeleton.
Source: Hatcher, Algebraic Topology, §2.2; `hg8_skel_closed`,
`attachment_triangle_boundary_mem`, and the explicit triangle injectivity. -/
theorem peripheral_standard_triangle_boundary (n : ℕ) :
    IsClosed (hg8_skel1 (peripheralStandardDelta n)) ∧
      (∀ τ, Topology.IsClosedEmbedding ((peripheralStandardDelta n).tri τ)) ∧
      ∀ τ a, a ∈ hg8_bd →
        (peripheralStandardDelta n).tri τ a ∈ hg8_skel1 (peripheralStandardDelta n) := by
  refine ⟨(hg8_skel_closed (peripheralStandardDelta n)).2.2, ?_, ?_⟩
  · intro τ
    exact ((peripheralStandardDelta n).tri τ).continuous.isClosedEmbedding
      (peripheral_standard_triangle_injective n τ)
  · intro τ a ha
    exact attachment_triangle_boundary_mem (peripheralStandardDelta n) τ a ha

#print axioms peripheral_standard_triangle_boundary

end HodgeLean.Foundations.Program.G34Native
