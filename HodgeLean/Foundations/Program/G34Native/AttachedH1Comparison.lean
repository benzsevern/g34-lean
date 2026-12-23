module

public import HodgeLean.Foundations.Program.G34Native.AttachedTriangleComparison

@[expose] public section

/-! # The oriented cellular map on first homology

These statements use the original singular chain map, including its signs.
-/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Attached intervals and triangles give the cellular-to-singular equivalence for any
puncture count. Both relative bases are formed from the supplied characteristic maps.
Source: Hatcher, Algebraic Topology, Theorem 2.35; the long exact sequences of the skeleta. -/
theorem attached_H1_comparison {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} {T : Type} [TopologicalSpace T] [T2Space T]
    (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    Function.Bijective (hg8_H1map F) := by
  obtain ⟨he, -⟩ := attached_edge_comparison F he
  obtain ⟨ht, hz⟩ := attached_triangle_comparison F ht
  exact hg8_H1map_bijective_of F hv he ht.2 (fun x => (hz 1 (by omega)).elim x 0)

#print axioms attached_H1_comparison
end HodgeLean.Foundations.Program.G34Native
